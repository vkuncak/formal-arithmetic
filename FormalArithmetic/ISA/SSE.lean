import FormalArithmetic.Float.EncodeRounded
import FormalArithmetic.Float.TininessThreshold
import FormalArithmetic.Float.RootRounding

/-!
# SSE arithmetic and packed writeback

A packed addition computes several sums but writes one register. Suppose
one lane adds a signaling NaN to 1, while another adds two finite numbers
large enough to overflow. Which exceptions can software see? If invalid
operation is unmasked, the first lane blocks the entire write. The new
overflow in the other lane never reaches the status register. Mask invalid
operation and the overflow can become visible.

MXCSR is the control and status register shared by the lanes. A *mask*
allows the instruction to handle an exception and continue. A *sticky flag*
records that the condition occurred and stays set until cleared. Only a
newly raised condition can inhibit the current write. Sections 12.2–12.5
distinguish flags raised while inspecting the operands from flags raised while
rounding. Combining the operand flags across lanes before testing the rounding
flags explains the priority in the example. The two tests express logical
priority and can share combinational operand classifiers.

`FormalArithmetic.ISA.SSE.writeback_iff` characterizes this decision for any
number of lanes. A small example packs $1/0$ with $2/1$. With divide-by-zero
unmasked the instruction sets ZE (the divide-by-zero flag) and suppresses the
write. Masking the exception writes positive infinity and 2, and still sets ZE.

For the register layout, Wikipedia illustrates the packed elements of an XMM
register. Intel's programming manual, volume 1, describes the MXCSR masks and
SIMD floating-point exceptions used here.
[Streaming SIMD Extensions](https://en.wikipedia.org/wiki/Streaming_SIMD_Extensions) ·
[Intel software developer’s manuals](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)
-/

namespace FormalArithmetic.ISA.SSE
open FormalArithmetic.Float

/-- **Source:** Chapter 12, Table 12.1.
**Definition:** Decode the two architectural rounding bits.
**Rationale:** x87 reuses this encoding at a different bit position.
**Formalization:** The low and high bits select one of the four IEEE modes. -/
def roundingMode (rc : BitVec 2) : RoundingMode :=
  if rc = 0 then .nearestEven else if rc = 1 then .towardNegative
  else if rc = 2 then .towardPositive else .towardZero

/-- **Source:** Chapter 12, §§12.3–12.5.
**Definition:** An exact numerical result with its zero sign, or an already selected encoding.
**Rationale:** NaN payloads and signed infinities have observable bit patterns.
**Formalization:** Finite magnitudes are stored here after all arithmetic rounding. -/
inductive Value (f : Format) where
  | finite (negative : Bool) (value : Rat)
  | bits (word : BitVec f.width)
  deriving DecidableEq, Repr

/-- **Source:** Chapters 5 and 12, §12.5.
**Definition:** Translate a result into its format's destination word.
**Rationale:** The finite encoder checks exact representability.
**Formalization:** An unsuccessful finite encoding is visible as an empty option. -/
def Value.encode {f : Format} : Value f → Option (BitVec f.width)
  | .bits word => some word
  | .finite neg v => (encodeFinite f neg v).map packFields

/-- **Source:** Chapter 5 and Chapter 12, §12.5.
**Statement:** An encoded finite destination decodes to the proposed magnitude and zero sign.
**Proof:** Recover the successful field encoding and apply the Chapter 5 encoder theorem.
**Formalization:** Sign on nonzero inputs follows the rational value. -/
theorem Value.encode_sound {f : Format} (neg : Bool) (v : Rat) (word : BitVec f.width)
    (h : (Value.finite neg v : Value f).encode = some word) :
    decodeFinite (unpackFields word) = some ((if v = 0 then neg else decide (v < 0)), v) := by
  cases hc : encodeFinite f neg v with
  | none => simp [Value.encode, hc] at h
  | some fs =>
    simp [Value.encode, hc] at h
    subst word
    rw [unpack_pack]
    exact encodeFinite_sound _ _ _ _ hc

/-- **Source:** Chapter 12, §12.5 and Chapter 5.
**Definition:** Largest finite normal magnitude with a format's exponent range and precision.
**Rationale:** Its leading significand is all ones, and its unbiased exponent equals the bias.
**Formalization:** Both factors are represented as exact rationals. -/
def maxNormal (f : Format) : Rat :=
  (2 - binaryScale (1 - (f.precision : Int))) * binaryScale f.bias

/-- **Source:** Chapter 5, largest finite normal, and Chapter 12, §12.5.
**Statement:** The normalized-significand limit equals the all-ones integer coefficient on its final grid.
**Proof:** Distribute the power of two over the significand subtraction and collect exponents.
**Formalization:** This connects the existing SSE range check with the common encoding theorem. -/
theorem maxNormal_eq_largestFinite (f : Format) : maxNormal f = largestFinite f := by
  let u : Int := (f.bias : Int) + 1 - f.precision
  have base : ((2^f.precision : Nat) : Rat)*binaryScale u = 2*binaryScale f.bias := by
    have coeff : ((2^f.precision : Nat) : Rat) = binaryScale (f.precision : Int) := by
      simp [binaryScale, Rat.zpow_natCast, Rat.natCast_pow]
    rw [coeff, ← binaryScale_add, show (f.precision : Int)+u = 1+f.bias by dsimp [u]; omega,
      binaryScale_add]
    rfl
  have sub : ((2^f.precision-1 : Nat) : Rat) = ((2^f.precision : Nat) : Rat)-1 := by
    have he := congrArg (fun n : Nat => (n : Rat)) (Nat.sub_add_cancel (show 1 ≤ 2^f.precision from Nat.two_pow_pos _))
    simp only [Rat.natCast_add] at he
    grind
  have factor : binaryScale (1 - (f.precision : Int)) * binaryScale f.bias = binaryScale u := by
    rw [← binaryScale_add]
    congr 1
    dsimp [u]
    omega
  unfold maxNormal largestFinite
  change (2 - _) * _ = _ * binaryScale u
  rw [sub]
  grind only

/-- **Source:** Chapter 12, §12.5.
**Definition:** Select signed infinity or the greatest finite magnitude on overflow.
**Rationale:** Directional rounding selects infinity only toward the result's sign. Nearest-even selects infinity on either sign.
**Formalization:** The finite branch is the last normal grid point of the storage format. -/
def overflowValue (f : Format) (mode : RoundingMode) (neg : Bool) : Value f :=
  if mode == .nearestEven || (mode == .towardNegative && neg) ||
      (mode == .towardPositive && !neg) then .bits (packFields (infinityFields f neg))
  else .finite neg (if neg then -(maxNormal f) else maxNormal f)

/-!
## Rounding a finite exact result

Near zero, a tiny exact sum and a tiny inexact sum can lead to different
status words even if both results are subnormal. To see where the
distinction comes from, first round the significand to $p$ bits with an
unrestricted exponent. Its magnitude selects the overflow, ordinary, or
tiny path. Overflow can deliver infinity or the signed maximum finite
number. In the tiny range with underflow masked, the control word selects
flushing to signed zero or rounding the original input on the subnormal
grid. On the gradual path, only an inexact rounding on that grid raises the
underflow and precision flags.
-/

/-- **Source:** Chapter 12, §12.5.
**Definition:** Select the rounded result and the post-computation flag bits for a finite nonzero input.
**Rationale:** Test tininess after unrestricted rounding, then round directly from the exact input on the denormal grid.
**Formalization:** Marks for overflow, underflow, and precision occupy bits 3, 4, and 5. An unmasked range exception suppresses this candidate at writeback. -/
def postFinite (f : Format) (p : Nat) (mode : RoundingMode) (masks : BitVec 6)
    (ftz : Bool) (u : Rat) : Value f × BitVec 6 :=
  let r := (roundPrecision mode p u).value
  let neg := decide (u < 0)
  let pe : BitVec 6 := if r = u then 0 else 32
  let emin := 1 - (f.bias : Int)
  if r.abs > maxNormal f then
    (overflowValue f mode neg, 8 ||| (if masks.getLsbD 3 then 32 else pe))
  else if r.abs < binaryScale emin then
    if !masks.getLsbD 4 then (.finite neg r, 16 ||| pe)
    else if ftz then (.finite neg 0, 48)
    else
      let d := (roundDenormal mode p emin u).value
      (.finite neg d, if d = u then 0 else 48)
  else (.finite neg r, pe)

/-- **Source:** Chapter 12, §12.5.
**Statement:** In the normal output range, the returned value is the precision-rounded result and only lost precision can raise a flag.
**Proof:** The two range bounds eliminate overflow and tininess.
**Formalization:** The flags depend on comparison with the original unrounded input. -/
theorem postFinite_normal (f : Format) (p : Nat) (mode : RoundingMode) (masks : BitVec 6)
    (ftz : Bool) (u r : Rat) (hr : (roundPrecision mode p u).value = r)
    (lo : binaryScale (1 - (f.bias : Int)) ≤ r.abs) (hi : r.abs ≤ maxNormal f) :
    postFinite f p mode masks ftz u = (.finite (decide (u < 0)) r, if r = u then 0 else 32) := by
  simp [postFinite, hr, Rat.not_lt.mpr lo, Rat.not_lt.mpr hi]

/-- **Source:** Chapter 12, §12.5.
**Statement:** A precision-exact input in the normal range returns its value and raises no flag in any mask or FTZ mode.
**Proof:** Substitute exact precision rounding and discharge the two range comparisons.
**Formalization:** Works for any positive representable normal magnitude and either sign. -/
theorem postFinite_exact {f : Format} {p : Nat} (mode : RoundingMode) (masks : BitVec 6)
    (ftz : Bool) {u : Rat} (hex : precisionExact u p)
    (lo : binaryScale (1 - (f.bias : Int)) ≤ u.abs) (hi : u.abs ≤ maxNormal f) :
    postFinite f p mode masks ftz u = (.finite (decide (u < 0)) u, 0) := by
  simp [postFinite, roundPrecision_exact mode p u hex, Rat.not_lt.mpr lo, Rat.not_lt.mpr hi]

/-- **Source:** Chapter 12, §§12.1 and 12.3.
**Definition:** Replace a denormal by a zero of the same sign when DAZ is set.
**Rationale:** The resulting operand feeds every subsequent exception check.
**Formalization:** The Chapter 5 classifier operates on the original fields. -/
def applyDAZ {f : Format} (daz : Bool) (a : Fields f) : Fields f :=
  if daz && classify a == .denormal then zeroFields f a.negative else a

/-- **Source:** Chapter 12, §§12.2–12.5.
**Definition:** One lane's candidate value and new flags on either side of the pre-computation test.
**Rationale:** Architectural priority crosses lane boundaries in packed operations.
**Formalization:** Flags use the low six MXCSR positions. -/
structure Lane (f : Format) where
  result : Value f
  pre : BitVec 6
  post : BitVec 6
  deriving DecidableEq, Repr

private def isNaN (c : EncodingClass) : Bool := c == .quietNaN || c == .signalingNaN

/-- **Source:** Chapter 12, §§12.3–12.4.
**Definition:** The four two-operand arithmetic operations.
**Rationale:** Each operation has different infinity, zero, and invalid combinations.
**Formalization:** SSE and x87 use the same arithmetic after their respective operand policies. -/
inductive BinaryOp where
  | add | sub | mul | div
  deriving DecidableEq, Repr

/-- **Source:** Chapter 12, §§12.3–12.4.
**Definition:** Outcome of combining the operand classes before finite arithmetic.
**Rationale:** A quotient by zero and an ordinary infinite result have different exception flags.
**Formalization:** Each signed special result retains its destination sign. -/
inductive BinaryCase where
  | invalid | divideByZero (neg : Bool) | infinity (neg : Bool) | zero (neg : Bool) | compute
  deriving DecidableEq, Repr

/-- **Source:** Chapter 12, Table 12.2 and §12.4.
**Definition:** Dispatch non-NaN operands to the appropriate special value or rational operation.
**Rationale:** Invalid outranks divide by zero, which in turn outranks a denormal operand flag.
**Formalization:** The sign of a finite quotient or product is the xor of operand signs, including signed zeros. -/
def binaryCase (op : BinaryOp) (ca cb : EncodingClass) (sa sb : Bool) : BinaryCase :=
  let ai := ca == .infinity
  let bi := cb == .infinity
  let az := ca == .zero
  let bz := cb == .zero
  let neg := sa ^^ sb
  match op with
  | .add | .sub =>
    let sb := if op == .sub then !sb else sb
    if ai && bi && sa != sb then .invalid
    else if ai then .infinity sa else if bi then .infinity sb else .compute
  | .mul =>
    if (ai && bz) || (bi && az) then .invalid
    else if ai || bi then .infinity neg else .compute
  | .div =>
    if (ai && bi) || (az && bz) then .invalid
    else if ai then .infinity neg else if bz then .divideByZero neg
    else if bi then .zero neg else .compute

/-- **Source:** Chapter 12, §12.4.
**Definition:** Exact rational operation after special operands have been handled.
**Rationale:** Round once from the mathematical result.
**Formalization:** An actual zero divisor takes the special-value path. -/
def BinaryOp.eval (op : BinaryOp) (x y : Rat) : Rat :=
  match op with
  | .add => x+y | .sub => x-y | .mul => x*y | .div => x/y

/-- **Source:** Chapter 12, §12.4.
**Definition:** Recover the architectural sign of an exact zero.
**Rationale:** Round-down cancels opposite addends to negative zero. Multiplication and division use the product sign.
**Formalization:** The additive case includes subtraction by complementing the subtrahend sign. -/
def zeroSign (op : BinaryOp) (sa sb : Bool) (mode : RoundingMode) : Bool :=
  match op with
  | .mul | .div => sa ^^ sb
  | .add | .sub =>
    let sb := if op == .sub then !sb else sb
    if sa == sb then sa else mode == .towardNegative

/-- **Source:** Chapter 12, Table 12.2 and §§12.4–12.5.
**Definition:** Execute one single- or double-format binary lane up to the packed writeback gate.
**Rationale:** The first NaN supplies the payload even when a later signaling NaN raises invalid.
**Formalization:** DAZ precedes classification and IEEE special cases take priority over finite arithmetic. -/
def binaryLane {f : Format} (op : BinaryOp) (mxcsr : BitVec 16) (a b : Fields f) : Lane f :=
  let a := applyDAZ (mxcsr.getLsbD 6) a
  let b := applyDAZ (mxcsr.getLsbD 6) b
  let ca := classify a
  let cb := classify b
  let mode := roundingMode (mxcsr.extractLsb' 13 2)
  if isNaN ca || isNaN cb then
    let chosen := if isNaN ca then a else b
    ⟨.bits (quietNaN (packFields chosen)), if ca == .signalingNaN || cb == .signalingNaN then 1 else 0, 0⟩
  else
    let pre : BitVec 6 := if ca == .denormal || cb == .denormal then 2 else 0
    match binaryCase op ca cb a.negative b.negative with
    | .invalid => ⟨.bits (indefiniteNaN f), 1, 0⟩
    | .divideByZero neg => ⟨.bits (packFields (infinityFields f neg)), 4, 0⟩
    | .infinity neg => ⟨.bits (packFields (infinityFields f neg)), pre, 0⟩
    | .zero neg => ⟨.finite neg 0, pre, 0⟩
    | .compute =>
      match decodeFinite a, decodeFinite b with
      | some (_, x), some (_, y) =>
        let u := op.eval x y
        if u = 0 then ⟨.finite (zeroSign op a.negative b.negative mode) 0, pre, 0⟩
        else
          let (value, flags) := postFinite f f.precision mode (mxcsr.extractLsb' 7 6) (mxcsr.getLsbD 15) u
          ⟨value, pre, flags⟩
      | _, _ => ⟨.bits (indefiniteNaN f), 1, 0⟩

/-- **Source:** Chapter 12, §§12.3–12.5.
**Statement:** Any binary operation on two normal operands with an exactly representable normal result returns it with clear exception flags.
**Proof:** Normal classification bypasses every special operand case. The exact-rounding theorem supplies the proposed result.
**Formalization:** The equation covers every MXCSR setting and applies before the packed writeback decision. -/
theorem binaryLane_exact {f : Format} (op : BinaryOp) (mxcsr : BitVec 16) (a b : Fields f) (x y : Rat)
    (ca : classify a = .normal) (cb : classify b = .normal)
    (da : decodeFinite a = some (a.negative, x)) (db : decodeFinite b = some (b.negative, y))
    (nz : op.eval x y ≠ 0) (hex : precisionExact (op.eval x y) f.precision)
    (lo : binaryScale (1 - (f.bias : Int)) ≤ (op.eval x y).abs) (hi : (op.eval x y).abs ≤ maxNormal f) :
    binaryLane op mxcsr a b = ⟨.finite (decide (op.eval x y < 0)) (op.eval x y), 0, 0⟩ := by
  have hc : binaryCase op .normal .normal a.negative b.negative = .compute := by cases op <;> rfl
  simp [binaryLane, applyDAZ, ca, cb, isNaN, da, db, hc, nz, postFinite_exact _ _ _ hex lo hi]

/-!
## Square root and fused multiplication

The specification uses exact arithmetic to decide what the hardware should
round. That poses an immediate question for square root. Even a binary input
such as 2 has an irrational root. Chapter 7 supplies a rational approximation
with two guard positions whose comparisons with rounding boundaries determine
the final rounding.

Fused multiply-add poses a different problem. All three operands are rational,
but rounding the product can erase the entire answer. Single precision can
represent both $1+2^{-23}$ and $1-2^{-23}$. Their exact product is
$1-2^{-46}$. Subtracting 1 in the fused operation produces $-2^{-46}$,
whereas rounding the product first would give 1 and lose that difference.
`FormalArithmetic.ISA.SSE.fmaLane_normal` connects this single rounding to
the destination and precision flag.
[Executable reference](https://github.com/acl2/acl2/blob/1552bf78633132de2f27267bed4f5848ec13c8ea/books/rtl/rel11/lib/excps.lisp#L266-L412)
-/

/-- **Source:** Chapter 7, Definition 7.3, and Chapter 12, §§12.3–12.5.
**Definition:** Compute one SSE square-root lane from the operand class and the guarded rational root.
**Rationale:** Signed zero survives square root. A negative nonzero operand produces an invalid exception.
**Formalization:** The Chapter 7 root uses internal precision p+2. Its parameter counts the positions before the odd marker. -/
def sqrtLane {f : Format} (mxcsr : BitVec 16) (input : Fields f) : Lane f :=
  let a := applyDAZ (mxcsr.getLsbD 6) input
  let c := classify a
  if isNaN c then ⟨.bits (quietNaN (packFields a)), if c == .signalingNaN then 1 else 0, 0⟩
  else if c == .zero then ⟨.finite a.negative 0, 0, 0⟩
  else if a.negative then ⟨.bits (indefiniteNaN f), 1, 0⟩
  else if c == .infinity then ⟨.bits (packFields a), 0, 0⟩
  else match decodeFinite a with
    | some (_, x) =>
      let (value, flags) := postFinite f f.precision (roundingMode (mxcsr.extractLsb' 13 2))
        (mxcsr.extractLsb' 7 6) (mxcsr.getLsbD 15) (rootApprox x (f.precision + 1))
      ⟨value, if c == .denormal then 2 else 0, flags⟩
    | none => ⟨.bits (indefiniteNaN f), 1, 0⟩

/-- **Source:** Chapter 12, §§12.3–12.5.
**Definition:** Produce a fused multiply-add lane with a single rounding of the exact product plus addend.
**Rationale:** NaN selection uses operand order a, b, c, while the invalid flag observes signaling NaNs in all positions.
**Formalization:** Undefined infinite products and sums precede the denormal flag, and an exact zero follows the two effective summand signs. -/
def fmaLane {f : Format} (mxcsr : BitVec 16) (a b c : Fields f) : Lane f :=
  let prepare := applyDAZ (f := f) (mxcsr.getLsbD 6)
  let a := prepare a
  let b := prepare b
  let c := prepare c
  let ca := classify a
  let cb := classify b
  let cc := classify c
  let signProd := a.negative ^^ b.negative
  let infProd := ca == .infinity || cb == .infinity
  let mode := roundingMode (mxcsr.extractLsb' 13 2)
  if isNaN ca || isNaN cb || isNaN cc then
    let chosen := if isNaN ca then a else if isNaN cb then b else c
    let invalid := ca == .signalingNaN || cb == .signalingNaN || cc == .signalingNaN
    ⟨.bits (quietNaN (packFields chosen)), if invalid then 1 else 0, 0⟩
  else if infProd && (ca == .zero || cb == .zero || (cc == .infinity && signProd != c.negative)) then
    ⟨.bits (indefiniteNaN f), 1, 0⟩
  else
    let pre : BitVec 6 := if ca == .denormal || cb == .denormal || cc == .denormal then 2 else 0
    if infProd then ⟨.bits (packFields (infinityFields f signProd)), pre, 0⟩
    else if cc == .infinity then ⟨.bits (packFields c), pre, 0⟩
    else match decodeFinite a, decodeFinite b, decodeFinite c with
      | some (_, x), some (_, y), some (_, z) =>
        let u := x*y+z
        if u = 0 then ⟨.finite (zeroSign .add signProd c.negative mode) 0, pre, 0⟩
        else
          let (v, flags) := postFinite f f.precision mode (mxcsr.extractLsb' 7 6) (mxcsr.getLsbD 15) u
          ⟨v, pre, flags⟩
      | _, _, _ => ⟨.bits (indefiniteNaN f), 1, 0⟩

/-- **Source:** Chapter 12, §§12.3–12.5.
**Statement:** For normal operands and a normal rounded nonzero fused sum, the lane does one rounding of the exact product plus addend and sets PE exactly on loss of precision.
**Proof:** Normal classification leaves all three operands intact. Apply the normal-range rounding contract to their exact rational expression.
**Formalization:** An intermediate product may exceed the destination range, provided the final rounded sum satisfies the stated bounds. -/
theorem fmaLane_normal {f : Format} (mxcsr : BitVec 16) (a b c : Fields f) (x y z r : Rat)
    (ca : classify a = .normal) (cb : classify b = .normal) (cc : classify c = .normal)
    (da : decodeFinite a = some (a.negative, x)) (db : decodeFinite b = some (b.negative, y))
    (dc : decodeFinite c = some (c.negative, z)) (nz : x*y+z ≠ 0)
    (hr : (roundPrecision (roundingMode (mxcsr.extractLsb' 13 2)) f.precision (x*y+z)).value = r)
    (lo : binaryScale (1 - (f.bias : Int)) ≤ r.abs) (hi : r.abs ≤ maxNormal f) :
    fmaLane mxcsr a b c =
      ⟨.finite (decide (x*y+z < 0)) r, 0, if r = x*y+z then 0 else 32⟩ := by
  simp [fmaLane, applyDAZ, ca, cb, cc, isNaN, da, db, dc, nz,
    postFinite_normal _ _ _ _ _ _ _ hr lo hi]

/-- **Source:** Chapter 7, Lemma 7.17, and Chapter 12, §§12.4–12.5.
**Statement:** The normal numerical destination of square root lies between the rounded endpoints of any rational bracket whose squares enclose the radicand.
**Proof:** Evaluate the normal lane, then use Chapter 7's guarded-root bracket theorem at the same architectural precision and mode.
**Formalization:** Rational comparisons express the root contract for both square and nonsquare inputs. -/
theorem sqrtLane_bracket {f : Format} (mxcsr : BitVec 16) (a : Fields f) (x l h r : Rat)
    (ca : classify a = .normal) (pos : a.negative = false) (da : decodeFinite a = some (false,x))
    (hx : 0 < x) (hh : 0 < h) (ll : l*l ≤ x) (hhx : x ≤ h*h)
    (hr : (roundPrecision (roundingMode (mxcsr.extractLsb' 13 2)) f.precision
      (rootApprox x (f.precision+1))).value = r)
    (lo : binaryScale (1 - (f.bias : Int)) ≤ r.abs) (hi : r.abs ≤ maxNormal f) :
    (sqrtLane mxcsr a).result = .finite false r ∧
      (roundPrecision (roundingMode (mxcsr.extractLsb' 13 2)) f.precision l).value ≤ r ∧
      r ≤ (roundPrecision (roundingMode (mxcsr.extractLsb' 13 2)) f.precision h).value := by
  have lower := (rootApprox_range x hx (f.precision+1) (by omega)).2.2.1
  have nonneg : 0 ≤ rootApprox x (f.precision+1) := Rat.le_trans (Rat.le_of_lt (binaryScale_pos _)) lower
  constructor
  · simp [sqrtLane, applyDAZ, ca, pos, isNaN, da, Rat.not_lt.mpr nonneg, postFinite_normal _ _ _ _ _ _ _ hr lo hi]
  · rw [← hr]
    exact rootApprox_round_bracket _ x l h f.precision (f.precision+1) hx hh
      (by have := f.precision_ge; omega) (by omega) ll hhx

private def unmasked (flags masks : BitVec 6) : Bool := (flags &&& ~~~masks) != 0

/-- **Source:** Chapter 12, §12.2.
**Definition:** Apply both packed exception gates and update MXCSR's sticky flags.
**Rationale:** A pre-computation trap makes all newly proposed post flags invisible. Any trap suppresses every lane's destination.
**Formalization:** A scalar instruction uses a singleton list. Successful output preserves lane order. -/
def writeback {f : Format} (mxcsr : BitVec 16) (lanes : List (Lane f)) :
    BitVec 16 × Option (List (Value f)) :=
  let masks := mxcsr.extractLsb' 7 6
  let pre := lanes.foldl (fun bits l => bits ||| l.pre) 0
  let post := lanes.foldl (fun bits l => bits ||| l.post) 0
  if unmasked pre masks then (mxcsr ||| pre.zeroExtend 16, none)
  else (mxcsr ||| (pre ||| post).zeroExtend 16, if unmasked post masks then none else some (lanes.map Lane.result))

/-- **Source:** Chapter 12, §§12.2–12.3.
**Statement:** An unmasked pre-computation flag inhibits every write and hides every newly proposed post flag.
**Proof:** The first aggregate mask test is nonzero, so writeback uses only the pre flags.
**Formalization:** Holds for any number of lanes and any old MXCSR flags. -/
theorem writeback_pre_trap {f : Format} (mxcsr : BitVec 16) (lanes : List (Lane f))
    (h : (lanes.foldl (fun bits l => bits ||| l.pre) (0 : BitVec 6) &&& ~~~(mxcsr.extractLsb' 7 6)) ≠ 0) :
    writeback mxcsr lanes =
      (mxcsr ||| (lanes.foldl (fun bits l => bits ||| l.pre) (0 : BitVec 6)).zeroExtend 16, none) := by
  unfold writeback unmasked
  dsimp only
  split
  · rfl
  · rename_i he
    exact False.elim (he (bne_iff_ne.mpr h))

/-- **Source:** Chapter 12, §§12.2 and 12.5.
**Statement:** All candidate values reach their destinations exactly when both aggregate sets of new flags are masked.
**Proof:** Split the two mask tests in architectural priority order.
**Formalization:** Old sticky flags play no role in either acceptance test. -/
theorem writeback_iff {f : Format} (mxcsr : BitVec 16) (lanes : List (Lane f)) :
    (writeback mxcsr lanes).2 = some (lanes.map Lane.result) ↔
      (lanes.foldl (fun bits l => bits ||| l.pre) (0 : BitVec 6) &&& ~~~(mxcsr.extractLsb' 7 6)) = 0 ∧
      (lanes.foldl (fun bits l => bits ||| l.post) (0 : BitVec 6) &&& ~~~(mxcsr.extractLsb' 7 6)) = 0 := by
  unfold writeback unmasked
  dsimp only
  split <;> simp_all

/-- **Source:** Chapter 12, §12.2.
**Definition:** Apply one packed binary instruction to a list of operand-word pairs.
**Rationale:** All lanes share the MXCSR controls. The two mask tests jointly govern the destination.
**Formalization:** Use a singleton for scalar arithmetic. Each successful lane result is available to the Chapter 5 word encoder. -/
def packedBinary (f : Format) (op : BinaryOp) (mxcsr : BitVec 16)
    (operands : List (BitVec f.width × BitVec f.width)) : BitVec 16 × Option (List (Value f)) :=
  writeback mxcsr (operands.map (fun (a,b) => binaryLane op mxcsr (unpackFields a) (unpackFields b)))

-- First lane: unmasked invalid. Second lane: post-computation overflow.
-- Only bit 0 joins the incoming MXCSR, and neither candidate is written.
example : writeback 0 [⟨Value.finite (f := singleFormat) false 1, 1, 0⟩,
    ⟨.finite false 2, 0, 8⟩] = (1, none) := by decide

-- The two normal single-precision operands 1 and 2 write the word for 3.
example :
    ((binaryLane .add 0x1f80 (unpackFields (f := singleFormat) 0x3f800000)
      (unpackFields (f := singleFormat) 0x40000000)).result.encode) = some 0x40400000 := by decide +kernel

-- An exact division by zero in either lane suppresses the entire vector.
-- With ZE masked, the corresponding lane receives infinity.
example : (packedBinary singleFormat .div 0
    [(0x3f800000,0), (0x40000000,0x3f800000)]) = (4, none) := by decide +kernel
example : (packedBinary singleFormat .div 0x1f80
    [(0x3f800000,0), (0x40000000,0x3f800000)]).2 =
    some [.bits 0x7f800000, .finite false 2] := by decide +kernel

-- The fused expression (1 + 2⁻²³)(1 − 2⁻²³) − 1 gives −2⁻⁴⁶.
-- A separately rounded single-precision product would give 1.
example : (fmaLane 0x1f80 (unpackFields (f := singleFormat) 0x3f800001)
    (unpackFields 0x3f7ffffe) (unpackFields 0xbf800000)).result.encode = some 0xa8800000 := by decide +kernel
example : (sqrtLane 0x1f80 (unpackFields (f := singleFormat) 0x40800000)).result.encode =
    some 0x40000000 := by decide +kernel

end FormalArithmetic.ISA.SSE
