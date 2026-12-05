import FormalArithmetic.ISA.SSE

/-!
# x87 precision and exception delivery

How can an 80-bit register give two different answers to the same addition?
On x87, precision control sets the number of significant bits retained by an
operation. The extended destination supplies the exponent range independently.
An addition may take its operands from extended registers or use a single-
or double-format memory operand and still write that extended destination.

Consider $1+2^{-24}$. At precision 24 this is exactly halfway between 1
and its successor. Nearest-even chooses 1 and sets PE, the precision
exception. At precision 64 the sum is exact and every exception flag stays
clear. Both outcomes fit the same register. The examples below check the
status along with the value. `FormalArithmetic.ISA.X87.binary_exact` states
the exact-normal contract at every supported precision for all four binary
operations.

Exception timing changes what the caller can recover. An unmasked invalid
operand suppresses the destination write. An unmasked exception discovered
while rounding writes a result for the trap handler. Both record a pending
exception in the status word. The model starts after the initial
pending-exception and stack-access checks of §13.3.

For the register organization, see the x87 overview. Monniaux traces how
keeping an intermediate in an extended register or storing it at a narrower
precision can change a program's answer.
[Wikipedia on x87](https://en.wikipedia.org/wiki/X87) ·
[The Pitfalls of Verifying Floating-Point Computations](https://doi.org/10.1145/1353445.1353446) ·
[Open text](https://arxiv.org/abs/cs/0701192)
-/

namespace FormalArithmetic.ISA.X87
open FormalArithmetic.Float
open FormalArithmetic.ISA.SSE (Value)

/-- **Source:** Chapter 13, §13.1 and Table 13.1.
**Definition:** Read the precision-control field FCW[9:8].
**Rationale:** The precision determines spacing, while all arithmetic destinations have extended storage.
**Formalization:** Return none for Table 13.1's reserved encoding 01. The companion ACL2 function fcw-pc assigns 24 to that encoding as a total-function convention. -/
def precision (fcw : BitVec 16) : Option Nat :=
  match (fcw.extractLsb' 8 2).toNat with
  | 0 => some 24
  | 2 => some 53
  | 3 => some 64
  | _ => none

/-- **Source:** Chapter 13, §§13.2–13.3, Figure 13.2.
**Definition:** Accumulate exception flags, install C1, and update ES and B from the sticky flags and current masks.
**Rationale:** ES and B are two architectural views of the pending unmasked condition.
**Formalization:** The bit mask preserves stack, tag-independent condition, and unrelated status bits. -/
def status (fcw fsw : BitVec 16) (raised : BitVec 6) (c1 : Bool) : BitVec 16 :=
  let flags := fsw.extractLsb' 0 6 ||| raised
  let pending := (flags &&& ~~~(fcw.extractLsb' 0 6)) != 0
  (fsw &&& 0x7d40) ||| flags.zeroExtend 16 ||| (if pending then 0x8080 else 0) |||
    (if c1 then 0x0200 else 0)

/-- **Source:** Chapter 13, §13.2.
**Statement:** The exception summary and busy bits both report whether an accumulated flag is unmasked. C1 reports the current operation's rounding decision.
**Proof:** Inspect bits 7, 15, and 9 of the status mask and inserted fields.
**Formalization:** Covers arbitrary incoming flags, newly raised flags, and mask bits. -/
theorem status_bits (fcw fsw : BitVec 16) (raised : BitVec 6) (c1 : Bool) :
    let s := status fcw fsw raised c1
    let pending := ((fsw.extractLsb' 0 6 ||| raised) &&& ~~~(fcw.extractLsb' 0 6)) != 0
    s.getLsbD 7 = pending ∧ s.getLsbD 15 = pending ∧ s.getLsbD 9 = c1 := by
  unfold status
  dsimp only
  split <;> cases c1 <;> simp_all

private def nanClass (c : EncodingClass) : Bool := c == .quietNaN || c == .signalingNaN
private def denormalClass (c : EncodingClass) : Bool := c == .denormal || c == .pseudoDenormal

private def extendedNaN {f : Format} (a : Fields f) : Fields extendedFormat :=
  let fraction := a.significand.toNat % 2 ^ (f.precision - 1)
  ⟨a.negative, BitVec.allOnes 15, BitVec.ofNat 64 (2^63 + fraction * 2^(64-f.precision))⟩

/-- **Source:** Chapter 13, §13.4.
**Definition:** Choose between two extended-format NaN payloads and set the quiet bit on the winner.
**Rationale:** The larger significand wins. When they match, prefer a positive sign if either input has it.
**Formalization:** Operands have already been widened to extended precision. -/
def selectNaN (a b : Fields extendedFormat) : BitVec extendedFormat.width :=
  let chosen :=
    if a.significand > b.significand then a
    else if a.significand < b.significand then b
    else if a.negative then b else a
  quietNaN (packFields chosen)

/-- **Source:** Chapter 13, §13.4.
**Statement:** Swapping two widened NaN operands cannot change the chosen result when their exponents agree.
**Proof:** Order the two significands and check both sign choices at equality.
**Formalization:** The exponent hypothesis holds for every extended NaN. -/
theorem selectNaN_comm (a b : Fields extendedFormat) (e : a.exponent = b.exponent) :
    selectNaN a b = selectNaN b a := by
  rcases a with ⟨an, ae, asig⟩
  rcases b with ⟨bn, be, bsig⟩
  change ae = be at e
  subst be
  unfold selectNaN
  by_cases less : asig < bsig
  · have rev : ¬ bsig < asig := by
      change asig.toNat < bsig.toNat at less
      change ¬ bsig.toNat < asig.toNat
      omega
    simp [less, rev, GT.gt]
  · by_cases more : bsig < asig
    · simp [less, more, GT.gt]
    · have eq : asig = bsig := by
        apply BitVec.eq_of_toNat_eq
        change ¬ asig.toNat < bsig.toNat at less
        change ¬ bsig.toNat < asig.toNat at more
        omega
      subst bsig
      cases an <;> cases bn <;> simp [GT.gt]

/-!
## A result for the trap handler

A rounded significand can still carry information after its exponent goes
out of range. For an unmasked range exception, §13.5 moves the already
rounded value back toward the representable range by scaling it by a power
of two. The exponent displacement is $3\cdot2^{13}=24576$ in either
direction. A shifted value still beyond the same end of the extended range
falls back to infinity or signed zero. On the ordinary shifted path, the
precision flag and C1 (the rounding-direction indication) record the
original rounding decision. For masked underflow, the reference rounds the
original input on the extended subnormal grid and retains any precision
exception from the first rounding.
[Executable reference for x87 rounding](https://github.com/acl2/acl2/blob/1552bf78633132de2f27267bed4f5848ec13c8ea/books/rtl/rel11/lib/excps.lisp#L525-L564)
-/

/-- **Source:** Chapter 13, §§13.3 and 13.5.
**Definition:** Produce the extended destination, raised flags, and C1 for a finite nonzero result.
**Rationale:** Unmasked range exceptions supply a shifted value for a trap handler. Other cases share the SSE rounding policy with gradual underflow.
**Formalization:** Extended storage fixes the exponent range. FCW precision controls the unrestricted rounding, and the extended format determines the denormal grid. -/
def postFinite (fcw : BitVec 16) (p : Nat) (u : Rat) : Value extendedFormat × BitVec 6 × Bool :=
  let mode := SSE.roundingMode (fcw.extractLsb' 10 2)
  let r := (roundPrecision mode p u).value
  let neg := decide (u < 0)
  let pe : BitVec 6 := if r = u then 0 else 32
  let away := decide (r.abs > u.abs)
  let max := SSE.maxNormal extendedFormat
  let min := binaryScale (1 - (extendedFormat.bias : Int))
  if r.abs > max && !fcw.getLsbD 3 then
    let shifted := r * binaryScale (-24576)
    if shifted.abs > max then (.bits (packFields (infinityFields extendedFormat neg)), 40, true)
    else (.finite neg shifted, 8 ||| pe, away)
  else if r.abs < min && !fcw.getLsbD 4 then
    let shifted := r * binaryScale 24576
    if shifted.abs < min then (.finite neg 0, 48, false)
    else (.finite neg shifted, 16 ||| pe, away)
  else if r.abs < min then
    let d := (roundDenormal mode extendedFormat.precision (1 - (extendedFormat.bias : Int)) u).value
    (.finite neg d, pe ||| (if d = u then 0 else 48), decide (d.abs > u.abs))
  else
    let (value, flags) := SSE.postFinite extendedFormat p mode (fcw.extractLsb' 0 6) false u
    let upward := match value with
      | .bits _ => true
      | .finite _ v => decide (v.abs > u.abs)
    (value, flags, upward)

/-- **Source:** Chapter 13, §13.5.
**Statement:** Any exactly representable normal sum is independent of the exception masks and clears C1.
**Proof:** Both range exceptions are impossible, and exact rounding returns the input value.
**Formalization:** The exponent bound is the extended format's at every precision setting. -/
theorem postFinite_exact (fcw : BitVec 16) (p : Nat) (u : Rat) (hex : precisionExact u p)
    (lo : binaryScale (1 - (extendedFormat.bias : Int)) ≤ u.abs) (hi : u.abs ≤ SSE.maxNormal extendedFormat) :
    postFinite fcw p u = (.finite (decide (u < 0)) u, 0, false) := by
  simp [postFinite, roundPrecision_exact _ _ _ hex, Rat.not_lt.mpr lo,
    Rat.not_lt.mpr hi, SSE.postFinite_exact _ _ _ hex lo hi]

/-- **Source:** Chapter 13, §13.5.
**Statement:** An unmasked overflow whose shifted value fits returns that value and records both the range exception and the original rounding direction.
**Proof:** The overflow test selects the negative exponent adjustment. The fit hypothesis selects its normal-result arm.
**Formalization:** The hypothesis and result use the unrestricted rounded value at the selected precision. -/
theorem unmasked_overflow_shift (fcw : BitVec 16) (p : Nat) (u : Rat)
    (r : Rat) (hr : (roundPrecision (SSE.roundingMode (fcw.extractLsb' 10 2)) p u).value = r)
    (overflow : SSE.maxNormal extendedFormat < r.abs) (om : fcw.getLsbD 3 = false)
    (fit : (r * binaryScale (-24576)).abs ≤ SSE.maxNormal extendedFormat) :
    postFinite fcw p u =
      (.finite (decide (u < 0)) (r * binaryScale (-24576)),
       8 ||| (if r = u then 0 else 32), decide (r.abs > u.abs)) := by
  unfold postFinite
  simp only [hr, overflow, decide_true, om, Bool.not_false, Bool.and_self, ite_true, Rat.not_lt.mpr fit, ite_false]

private theorem ep_min_le_max : binaryScale (1 - (extendedFormat.bias : Int)) ≤ SSE.maxNormal extendedFormat := by
  decide +kernel

/-- **Source:** Chapter 13, §13.5, unmasked underflow.
**Statement:** Multiply the precision-rounded input by 2^24576. If it reaches the normal range, return the shifted value, set UE, and retain the precision and C1 tests on the original rounding.
**Proof:** Tininess excludes overflow, and the normal lower bound on the shifted result excludes the signed-zero fallback.
**Formalization:** The mask bit is clear and the range test precedes extended-word encoding. -/
theorem unmasked_underflow_shift (fcw : BitVec 16) (p : Nat) (u r : Rat)
    (hr : (roundPrecision (SSE.roundingMode (fcw.extractLsb' 10 2)) p u).value = r)
    (tiny : r.abs < binaryScale (1 - (extendedFormat.bias : Int))) (um : fcw.getLsbD 4 = false)
    (fit : binaryScale (1 - (extendedFormat.bias : Int)) ≤ (r * binaryScale 24576).abs) :
    postFinite fcw p u =
      (.finite (decide (u < 0)) (r * binaryScale 24576), 16 ||| (if r = u then 0 else 32),
       decide (r.abs > u.abs)) := by
  have noOverflow := Rat.not_lt.mpr (Rat.le_trans (Rat.le_of_lt tiny) ep_min_le_max)
  unfold postFinite
  simp only [hr, noOverflow, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
    tiny, decide_true, um, Bool.not_false, Bool.and_self, ite_true, Rat.not_lt.mpr fit]

/-- **Source:** Chapter 13, §13.5, unmasked underflow.
**Statement:** A shifted result that still falls below the extended normal range becomes a zero carrying the sign of the input, sets UE and PE, and clears C1.
**Proof:** Both tininess tests succeed in the unmasked underflow branch.
**Formalization:** The output tuple includes every newly raised flag before accumulation in FSW. -/
theorem unmasked_underflow_zero (fcw : BitVec 16) (p : Nat) (u r : Rat)
    (hr : (roundPrecision (SSE.roundingMode (fcw.extractLsb' 10 2)) p u).value = r)
    (tiny : r.abs < binaryScale (1 - (extendedFormat.bias : Int))) (um : fcw.getLsbD 4 = false)
    (stillTiny : (r * binaryScale 24576).abs < binaryScale (1 - (extendedFormat.bias : Int))) :
    postFinite fcw p u = (.finite (decide (u < 0)) 0, 48, false) := by
  have noOverflow := Rat.not_lt.mpr (Rat.le_trans (Rat.le_of_lt tiny) ep_min_le_max)
  unfold postFinite
  simp only [hr, noOverflow, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
    tiny, decide_true, um, Bool.not_false, Bool.and_self, ite_true, stillTiny]

private theorem postFinite_normal (fcw : BitVec 16) (p : Nat) (u r : Rat)
    (hr : (roundPrecision (SSE.roundingMode (fcw.extractLsb' 10 2)) p u).value = r)
    (lo : binaryScale (1 - (extendedFormat.bias : Int)) ≤ r.abs) (hi : r.abs ≤ SSE.maxNormal extendedFormat) :
    postFinite fcw p u = (.finite (decide (u < 0)) r, if r = u then 0 else 32, decide (r.abs > u.abs)) := by
  simp [postFinite, hr, Rat.not_lt.mpr lo, Rat.not_lt.mpr hi, SSE.postFinite_normal _ _ _ _ _ _ _ hr lo hi]

/-- **Source:** Chapter 13, §13.3.
**Definition:** Finalize a scalar operation using its pre flags and its proposed result, post flags, and C1.
**Rationale:** An unmasked pre-computation exception prevents the destination write. An unmasked post-computation condition still writes a result.
**Formalization:** The pair returns FSW and an optional value for the extended register. -/
def writeback (fcw fsw : BitVec 16) (pre post : BitVec 6) (c1 : Bool) (v : Value extendedFormat) :
    BitVec 16 × Option (Value extendedFormat) :=
  if (pre &&& ~~~(fcw.extractLsb' 0 6)) != 0 then (status fcw fsw pre false, none)
  else (status fcw fsw (pre ||| post) c1, some v)

/-- **Source:** Chapter 13, §13.3.
**Statement:** An x87 result is written exactly when all pre-computation flags are masked, regardless of post-computation flags.
**Proof:** Evaluate the pre-computation mask test.
**Formalization:** This includes the value produced for an unmasked range exception. -/
theorem writeback_iff (fcw fsw : BitVec 16) (pre post : BitVec 6) (c1 : Bool) (v : Value extendedFormat) :
    (writeback fcw fsw pre post c1 v).2 = some v ↔ (pre &&& ~~~(fcw.extractLsb' 0 6)) = 0 := by
  unfold writeback
  split <;> simp_all

/-- **Source:** Chapter 13, §§13.1–13.5.
**Definition:** Execute x87 addition, subtraction, multiplication, or division from two decoded field records to status and an extended-register result.
**Rationale:** A register operand has extended format. Retaining a memory operand's original format preserves denormal detection before widening.
**Formalization:** Legal source formats are SP, DP, and EP. The outer option marks the reserved precision-control encoding. -/
def binary {f g : Format} (op : SSE.BinaryOp) (fcw fsw : BitVec 16) (a : Fields f) (b : Fields g) :
    Option (BitVec 16 × Option (Value extendedFormat)) := do
  let p ← precision fcw
  let ca := classify a
  let cb := classify b
  let indefinite := Value.bits (indefiniteNaN extendedFormat)
  if ca == .unsupported || cb == .unsupported then
    return writeback fcw fsw 1 0 false indefinite
  if nanClass ca || nanClass cb then
    let ea := extendedNaN a
    let eb := extendedNaN b
    let result := if nanClass ca && nanClass cb then selectNaN ea eb
      else quietNaN (packFields (if nanClass ca then ea else eb))
    let flags := if ca == .signalingNaN || cb == .signalingNaN then 1 else 0
    return writeback fcw fsw flags 0 false (.bits result)
  let pre : BitVec 6 := if denormalClass ca || denormalClass cb then 2 else 0
  match SSE.binaryCase op ca cb a.negative b.negative with
  | .invalid => return writeback fcw fsw 1 0 false indefinite
  | .divideByZero neg =>
    return writeback fcw fsw 4 0 false (.bits (packFields (infinityFields extendedFormat neg)))
  | .infinity neg =>
    return writeback fcw fsw pre 0 false (.bits (packFields (infinityFields extendedFormat neg)))
  | .zero neg => return writeback fcw fsw pre 0 false (.finite neg 0)
  | .compute =>
    match decodeFinite a, decodeFinite b with
    | some (_, x), some (_, y) =>
      let u := op.eval x y
      if u = 0 then
        let neg := SSE.zeroSign op a.negative b.negative (SSE.roundingMode (fcw.extractLsb' 10 2))
        return writeback fcw fsw pre 0 false (.finite neg 0)
      let (value, flags, c1) := postFinite fcw p u
      return writeback fcw fsw pre flags c1 value
    | _, _ => return writeback fcw fsw 1 0 false indefinite

/-- **Source:** Chapter 13, §§13.1–13.5.
**Statement:** Two normal operands with an exactly representable nonzero normal result write their exact rational result to an extended register at the selected precision.
**Proof:** Normal operand classes bypass the exceptional inputs. The range and precision hypotheses establish the finite rounding result, and the pre mask test admits the write.
**Formalization:** Covers all four binary operations with independent input formats. Existing flag bits are accumulated and C1 is cleared. -/
theorem binary_exact {f g : Format} (op : SSE.BinaryOp) (fcw fsw : BitVec 16) (p : Nat)
    (a : Fields f) (b : Fields g) (x y : Rat) (pc : precision fcw = some p)
    (ca : classify a = .normal) (cb : classify b = .normal)
    (da : decodeFinite a = some (a.negative, x)) (db : decodeFinite b = some (b.negative, y))
    (nz : op.eval x y ≠ 0) (hex : precisionExact (op.eval x y) p)
    (lo : binaryScale (1 - (extendedFormat.bias : Int)) ≤ (op.eval x y).abs)
    (hi : (op.eval x y).abs ≤ SSE.maxNormal extendedFormat) :
    binary op fcw fsw a b = some (status fcw fsw 0 false,
      some (.finite (decide (op.eval x y < 0)) (op.eval x y))) := by
  have hc : SSE.binaryCase op .normal .normal a.negative b.negative = .compute := by cases op <;> rfl
  simp [binary, pc, ca, cb, nanClass, denormalClass, hc, da, db, nz,
    postFinite_exact _ _ _ hex lo hi, writeback]

/-- **Source:** Chapter 13, §§13.4–13.5, and Chapter 7, Definition 7.3.
**Definition:** Execute scalar square root on an SP, DP, or EP operand with extended-register writeback.
**Rationale:** Signaling and unsupported operands raise invalid. Pseudo-denormals take the denormal exception path before numerical processing.
**Formalization:** Section 13's reference uses 66 internal root bits for all FCW precision selections. -/
def sqrt {f : Format} (fcw fsw : BitVec 16) (a : Fields f) :
    Option (BitVec 16 × Option (Value extendedFormat)) := do
  let p ← precision fcw
  let c := classify a
  let invalid := writeback fcw fsw 1 0 false (.bits (indefiniteNaN extendedFormat))
  if c == .unsupported then return invalid
  if nanClass c then
    return writeback fcw fsw (if c == .signalingNaN then 1 else 0) 0 false
      (.bits (quietNaN (packFields (extendedNaN a))))
  if c == .zero then return writeback fcw fsw 0 0 false (.finite a.negative 0)
  if a.negative then return invalid
  if c == .infinity then return writeback fcw fsw 0 0 false (.bits (packFields (infinityFields extendedFormat false)))
  match decodeFinite a with
  | some (_, x) =>
    let (v, flags, c1) := postFinite fcw p (rootApprox x 65)
    return writeback fcw fsw (if denormalClass c then 2 else 0) flags c1 v
  | none => return invalid

/-- **Source:** Chapter 7, Lemma 7.17 and Chapter 13, §13.5.
**Statement:** At a valid precision, square root of a positive normal operand writes the rounded guarded root and its status in the normal range. The written value lies between the rounded endpoints of any positive-side square bracket.
**Proof:** Use the normal-result rounding contract and Chapter 7's guarded-root theorem. All valid FCW precisions fit the 66-bit guarded input.
**Formalization:** The output exposes both PE and C1 through the architectural status update, including when precision is unmasked. -/
theorem sqrt_bracket {f : Format} (fcw fsw : BitVec 16) (p : Nat) (a : Fields f) (x l h r : Rat)
    (pc : precision fcw = some p) (ca : classify a = .normal) (sign : a.negative = false)
    (da : decodeFinite a = some (false,x)) (hx : 0 < x) (hh : 0 < h)
    (ll : l*l ≤ x) (hhx : x ≤ h*h)
    (hr : (roundPrecision (SSE.roundingMode (fcw.extractLsb' 10 2)) p (rootApprox x 65)).value = r)
    (lo : binaryScale (1 - (extendedFormat.bias : Int)) ≤ r.abs) (hi : r.abs ≤ SSE.maxNormal extendedFormat) :
    sqrt fcw fsw a = some (status fcw fsw (if r = rootApprox x 65 then 0 else 32)
      (decide (r.abs > (rootApprox x 65).abs)), some (.finite false r)) ∧
      (roundPrecision (SSE.roundingMode (fcw.extractLsb' 10 2)) p l).value ≤ r ∧
      r ≤ (roundPrecision (SSE.roundingMode (fcw.extractLsb' 10 2)) p h).value := by
  have legal : p = 24 ∨ p = 53 ∨ p = 64 := by unfold precision at pc; split at pc <;> simp_all
  have lower := (rootApprox_range x hx 65 (by decide)).2.2.1
  have nonneg : 0 ≤ rootApprox x 65 := Rat.le_trans (Rat.le_of_lt (binaryScale_pos _)) lower
  constructor
  · simp [sqrt, pc, ca, sign, nanClass, denormalClass, da, postFinite_normal _ _ _ _ hr lo hi,
      Rat.not_lt.mpr nonneg, writeback]
  · rw [← hr]
    exact rootApprox_round_bracket _ _ _ _ p 65 hx hh (by omega) (by omega) ll hhx

-- Six unmasked conditions, and a precision exception only. The write occurs
-- while PE, ES and B all become visible in the returned status.
example : writeback 0 0 0 32 false (.finite false 1) =
    (0x80a0, some (.finite false 1)) := by decide

-- Nearest-even precision 24 loses half an ulp. At precision 64 the same
-- operation writes the exact rational value with all status bits clear.
example : binary .add 0x003f 0 (unpackFields (f := singleFormat) 0x3f800000)
    (unpackFields (f := singleFormat) 0x33800000) =
    some (32, some (.finite false 1)) := by decide +kernel
example : binary .add 0x033f 0 (unpackFields (f := singleFormat) 0x3f800000)
    (unpackFields (f := singleFormat) 0x33800000) =
    some (0, some (.finite false (16777217/16777216))) := by decide +kernel

end FormalArithmetic.ISA.X87
