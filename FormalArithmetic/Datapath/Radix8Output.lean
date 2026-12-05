import FormalArithmetic.Datapath.Radix8Clock
import FormalArithmetic.Float.Rounding
/-!
# Correct rounding from the stored quotient words

A negative quotient digit can create a borrow right through a long run
of zeros in the prefix. Holding the prefix and its predecessor side by
side lets the circuit resolve that borrow by selection. It appends the
low three bits of the digit to the selected word. For example, appending $-1$ to prefix 3 yields $2 \cdot 8+7=23$.
This produces $8 \cdot 3-1$ using a selection and concatenation. During
one paired clock the two quotient updates consume the digits actually
selected by the direct and look-ahead residual circuits (Lemma 18.7).

At the last clock, recombine the 71-bit remainder rows. A negative signed
difference selects the predecessor. A zero difference certifies exactness
at this digit position. For binary32, four paired clocks leave 24 fractional
bits. For binary16 and binary64, the last clock also supplies one bit beyond
the requested 11 or 53 bits. Fold that extra position into sticky before
the Chapter 6 rounding decision.

The output theorem covers any precision through 54 and either result sign.
Its preconditions describe the two normalized fixed-point operand ports.
It connects the stored quotient, guard, and sticky to the exact signed
normalized result and inexact flag (§18.4).

With $x=7/8$ and $d=3/4$, the exact quotient is $7/6$. On the
binary16 normal grid at this exponent, the nearest-even result is
$1195/1024$. The residual is nonzero at the final clock and the
discarded information sets the inexact flag.
-/

namespace FormalArithmetic.Datapath.Radix8
open FormalArithmetic.SRT FormalArithmetic.Float

private theorem maxIndex (row : Nat → Int) (e : Int) (n : Nat) : selectIndex row e n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => simp only [selectIndex]; split <;> omega

/-- **Source:** Russinoff §§10.3, 18.3 and 19.3.
**Statement:** All table entries select a digit between negative four and four.
**Proof:** Count the eight monotone threshold decisions.
**Formalization:** The bound holds for every table index and truncated estimate. -/
theorem legalDigit (bin : Fin 64) (e : Int) :
    -4 ≤ div8Digit bin e ∧ div8Digit bin e ≤ 4 := by
  have h := maxIndex (div8Threshold bin) e 8
  unfold div8Digit; omega

/-- **Source:** Russinoff §§18.3 and 19.3.
**Definition:** Append a signed radix-eight digit to the quotient and predecessor registers.
**Rationale:** The incoming digit chooses the prefix to concatenate with its low three bits.
**Formalization:** The storage width is a parameter, including 56 and 65 bits. -/
def wordDigit {w : Nat} (q qm : BitVec w) (k : Int) : BitVec w × BitVec w :=
  ((if k<0 then qm else q)*8 + BitVec.ofInt w (k%8),
   (if k≤0 then qm else q)*8 + BitVec.ofInt w ((k-1)%8))

/-- **Source:** Russinoff Lemmas 18.7 and 19.15.
**Statement:** Appending a legal digit to an encoded prefix produces the new prefix and its predecessor modulo the register width.
**Proof:** Lift the unbounded digit-append identity into the fixed-width ring.
**Formalization:** All register wraparound follows the bit-vector semantics. -/
theorem wordDigit_eq {w : Nat} (q k : Int) (lo : -4≤k) (hi : k≤4) :
    wordDigit (BitVec.ofInt w q) (BitVec.ofInt w (q-1)) k =
      (BitVec.ofInt w (8*q+k), BitVec.ofInt w (8*q+k-1)) := by
  have h := appendDigit_correct q k lo hi
  have l := congrArg Prod.fst h
  have r := congrArg Prod.snd h
  simp only [appendDigit] at l r
  unfold wordDigit
  rw [← r, ← l]
  simp only [BitVec.ofInt_add, BitVec.ofInt_mul, apply_ite (BitVec.ofInt w)]
  rfl

private def emitted (bin : Fin 64) (div : BitVec 71) (r : FeedbackRegisters) : Int × Int :=
  let a := div8Digit bin (directEstimate r.pos r.neg).toInt
  (a, div8Digit bin (predictedEstimate r.olderPos r.olderNeg div r.olderDigit.toInt a).toInt)

/-- **Source:** Russinoff §18.3, Lemma 18.7 and the paired-digit schedule.
**Definition:** A pair of fixed-width registers holds the quotient prefix and its predecessor. Each clock appends both digits selected by the real feedback estimators.
**Rationale:** A negative digit borrows from the predecessor without propagating a borrow across the whole coefficientAt.
**Formalization:** The width can be configured independently of the residual words. -/
def quotientAt (w : Nat) (bin : Fin 64) (input div : BitVec 71) : Nat → BitVec w × BitVec w
  | 0 =>
    let k := div8Digit bin (directEstimate input 0).toInt
    (BitVec.ofInt w k, BitVec.ofInt w (k-1))
  | c+1 =>
    let qr := quotientAt w bin input div c
    let ks := emitted bin div (registersAt bin input div c)
    let tmp := wordDigit qr.1 qr.2 ks.1
    wordDigit tmp.1 tmp.2 ks.2

private def coefficientAt (bin : Fin 64) (input div : BitVec 71) : Nat → Int
  | 0 => div8Digit bin (directEstimate input 0).toInt
  | c+1 =>
    let ks := emitted bin div (registersAt bin input div c)
    8*(8*coefficientAt bin input div c+ks.1)+ks.2

private theorem quotientAt_eq (w : Nat) (bin : Fin 64) (input div : BitVec 71) (c : Nat) :
    let q := coefficientAt bin input div c
    quotientAt w bin input div c = (BitVec.ofInt w q, BitVec.ofInt w (q-1)) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    let ks := emitted bin div (registersAt bin input div c)
    have l : -4 ≤ ks.1 ∧ ks.1 ≤ 4 := legalDigit _ _
    have r : -4 ≤ ks.2 ∧ ks.2 ≤ 4 := legalDigit _ _
    dsimp only [quotientAt,coefficientAt]
    rw [ih, wordDigit_eq _ ks.1 l.1 l.2, wordDigit_eq _ ks.2 r.1 r.2]

private theorem prefix_value (x d : Rat) (input div : BitVec 71) (c : Nat) :
    let s := arithmeticAt x d input div c
    s.value=s.place*(coefficientAt (div8Bin d) input div c : Rat) := by
  induction c with
  | zero =>
    change 0+8/8*(_ : Rat) = 8/8*_
    simp only [coefficientAt]; grind
  | succ c ih =>
    let ks := emitted (div8Bin d) div (registersAt (div8Bin d) input div c)
    let s := arithmeticAt x d input div c
    let q := coefficientAt (div8Bin d) input div c
    change s.value+s.place/8*(ks.1 : Rat)+s.place/8/8*(ks.2 : Rat) =
      s.place/8/8*((8*(8*q+ks.1)+ks.2 : Int) : Rat)
    change s.value = s.place*(q : Rat) at ih
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat]
    grind

/-- **Source:** Russinoff Lemmas 18.11 and 19.18.
**Statement:** The signed difference of the residual rows decodes the exact residual on its representable interval.
**Proof:** Reduce the row identity modulo the word width, then apply signed decoding.
**Formalization:** The input equation carries an arbitrary wrap count. -/
theorem decodedResidual (p n : BitVec 71) (r w : Int)
    (lo : -(2^70) ≤ r) (hi : r < 2^70)
    (rep : r=(p.toNat : Int)-n.toNat+2^71*w) :
    (p-n).toInt = r := by
  have eqn : p-n=BitVec.ofInt 71 r := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofInt]
    have nb := n.isLt
    omega
  rw [eqn]
  exact BitVec.toInt_ofInt_eq_self (by decide) lo hi

private theorem place_grid (x d : Rat) (input div : BitVec 71) (c : Nat) :
    (arithmeticAt x d input div c).place * (2 : Rat)^(6*c) = 1 := by
  induction c with
  | zero => change (8/8 : Rat)*1=1; decide +kernel
  | succ c ih =>
    change (arithmeticAt x d input div c).place/8/8*2^(6*(c+1))=1
    rw [show 6*(c+1)=6*c+6 by omega]; grind

private theorem floorCorrection (q : Int) (e : Rat) (lo : -1 < e) (hi : e < 1) :
    ((q : Rat)+e).floor = (if e < 0 then q-1 else q) ∧
    (((q : Rat)+e) = (((q : Rat)+e).floor : Rat) ↔ e=0) := by
  have eqn : e.floor = if e < 0 then -1 else 0 := by
    split
    · apply Int.le_antisymm
      · have : e.floor < (0 : Int) := Rat.floor_lt_iff.mpr (by exact ‹e < 0›)
        omega
      · apply Rat.le_floor_iff.mpr; grind
    · apply Int.le_antisymm
      · have : e.floor < (1 : Int) := Rat.floor_lt_iff.mpr hi
        omega
      · apply Rat.le_floor_iff.mpr; grind
  rw [Rat.add_comm (q : Rat) e, Rat.floor_add_intCast, eqn]
  split <;> simp only [Rat.intCast_add, Rat.intCast_neg, Rat.intCast_one, Rat.intCast_zero] <;> grind

private theorem wordValue (v : Int) (lo : 0≤v) (hi : v<2^56) :
    (((BitVec.ofInt 56 v).toNat : Nat) : Int)=v := by
  simp only [BitVec.toNat_ofInt]; omega

/-- **Source:** Russinoff §18.4, Lemmas 18.11–18.13.
**Definition:** Select the 56-bit stored quotient or its predecessor from the sign of the recombined word residual, and test exactness.
**Rationale:** The sign resolves the direction of the last approximation error before precision-specific bits are dropped.
**Formalization:** The pair contains the unsigned decoded coefficient and the zero-residual flag. -/
def outputAt (bin : Fin 64) (input div : BitVec 71) (c : Nat) : Int × Bool :=
  let regs := registersAt bin input div c
  let qs := quotientAt 56 bin input div c
  let r := (regs.pos-regs.neg).toInt
  (((if r<0 then qs.2 else qs.1).toNat : Int), decide (r=0))

/-- **Source:** Russinoff §18.4, residual-dependent correction.
**Statement:** At any clock through the maximum binary64 iteration count, the registered outputs equal the exact truncated quotient and its exactness flag.
**Proof:** Decode the measured residual and quotient. Conservation and the residual bound place the true quotient within one unit of the signed-digit coefficient, which fits 56 bits through nine clocks.
**Formalization:** The equality is on the grid with six fractional places per iterative clock. -/
theorem outputAt_correct (x d : Rat) (input div : BitVec 71)
    (dl : 1/2 ≤ d) (dh : d<1) (xl : 0<x) (xh : x<2*d)
    (divRep : d=(div.toNat : Rat)/2^67) (inputRep : x/8=(input.toNat : Rat)/2^67)
    (c : Nat) (limit : c≤9) :
    let z := 2^(6*c)*(x/d)
    outputAt (div8Bin d) input div c = (z.floor, decide (z=(z.floor : Rat))) := by
  let regs := registersAt (div8Bin d) input div c
  let s := arithmeticAt x d input div c
  let k := (2 : Rat)^(6*c)
  let q := coefficientAt (div8Bin d) input div c
  let z := k*(x/d)
  have kp : 0 < k := Rat.pow_pos (by decide)
  have dp : 0 < d := by grind
  have xp : 0 < x/d := (Rat.lt_div_iff dp).mpr (by grind)
  have xlt : x/d < 2 := (Rat.div_lt_iff dp).mpr xh
  have zp : 0<z := Rat.mul_pos kp xp
  have kboundN := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6*c ≤ 54)
  have kb : k ≤ (2 : Rat)^54 := by dsimp [k]; exact_mod_cast kboundN
  have zu : z < 2*k := by
    have := Rat.mul_lt_mul_of_pos_left xlt kp; dsimp [z]; grind
  obtain ⟨lo,hi,r,now,hist,dec,rep,_⟩ := registersAt_represents x d input div dl dh xl xh divRep inputRep c
  change s.remainder = (r : Rat)/2^67 at dec
  change -(4/7*d) ≤ s.remainder at lo
  change s.remainder ≤ 4/7*d at hi
  have rl : -(2 : Rat)^70 ≤ (r : Rat) := by grind
  have rh : (r : Rat)<(2 : Rat)^70 := by grind
  have bits := decodedResidual regs.pos regs.neg r now (Rat.intCast_le_intCast.mp (by
    simpa only [Rat.intCast_pow,Rat.intCast_neg,Rat.intCast_ofNat] using rl))
    (Rat.intCast_lt_intCast.mp (by simpa only [Rat.intCast_pow,Rat.intCast_ofNat] using rh)) rep
  have val : s.value=s.place*(q : Rat) := prefix_value _ _ _ _ _
  have dividend : d*s.value+s.place*s.remainder=x := arithmeticAt_represents _ _ _ _ _
  have grid : s.place*k=1 := place_grid _ _ _ _ _
  have cancel := Rat.div_mul_cancel (a := x) (b := d) (by grind)
  have rdiv := Rat.div_mul_cancel (a := s.remainder) (b := d) (by grind)
  have scaled : z=(q : Rat)+s.remainder/d := by dsimp [z]; grind
  have less : -1 < s.remainder/d := (Rat.lt_div_iff dp).mpr (by grind)
  have more : s.remainder/d < 1 := (Rat.div_lt_iff dp).mpr (by grind)
  let fixedQ := if r<0 then q-1 else q
  have signr : s.remainder/d < 0 ↔ r<0 := by
    rw [Rat.div_lt_iff dp, Rat.zero_mul, dec, Rat.div_lt_iff (Rat.pow_pos (by decide : (0 : Rat)<2)),
      Rat.zero_mul, Rat.intCast_neg_iff]
  have zr : s.remainder/d = 0 ↔ r=0 := by
    have c1 := Rat.div_mul_cancel (a := (r : Rat)) (b := 2^67) (by decide +kernel)
    constructor
    · intro zero
      have eqn : (r : Rat)=0 := by grind
      exact Rat.intCast_eq_zero_iff.mp eqn
    · intro zero; have eqn := Rat.intCast_eq_zero_iff.mpr zero; grind
  have facts := floorCorrection q (s.remainder/d) less more
  have trueFloor : z.floor = fixedQ := by rw [scaled, facts.1]; simp only [fixedQ, signr]
  have flp : 0≤fixedQ := by rw [← trueFloor]; apply Rat.le_floor_iff.mpr; grind
  have flu : fixedQ<2^56 := by
    rw [← trueFloor]; apply Rat.floor_lt_iff.mpr
    simp only [Rat.intCast_pow, Rat.intCast_ofNat]; grind
  have ze : z=(z.floor : Rat) ↔ r=0 := by
    rw [scaled]; exact facts.2.trans zr
  unfold outputAt
  let qs := quotientAt 56 (div8Bin d) input div c
  change (((if (regs.pos-regs.neg).toInt<0 then qs.2 else qs.1).toNat : Int),
    decide ((regs.pos-regs.neg).toInt=0)) = (z.floor,decide (z=(z.floor : Rat)))
  rw [bits]
  simp only [ze]
  rw [trueFloor]
  have qq : qs = (BitVec.ofInt 56 q, BitVec.ofInt 56 (q-1)) := quotientAt_eq _ _ _ _ _
  rw [qq]
  apply Prod.ext
  · dsimp only; by_cases sg : r<0
    · simp only [sg,ite_true,fixedQ] at flp flu ⊢
      exact wordValue _ flp flu
    · simp only [sg,ite_false,fixedQ] at flp flu ⊢
      exact wordValue _ flp flu
  · rfl

/-- **Source:** Russinoff §18.4, normalized division and rounding.
**Definition:** Read the paired kernel's corrected quotient and exactness, discard surplus positions, and round at the requested precision.
**Rationale:** The retained guard bit and discarded-bit sticky distinguish exact, below-midpoint, tie, and above-midpoint cases.
**Formalization:** The input bin is the divisor's normalized six-bit table address. -/
def roundOutput (mode : RoundingMode) (negative : Bool) (p : Nat) (bin : Fin 64)
    (input div : BitVec 71) : Rounded :=
  let c := (p+5)/6
  roundGuarded mode negative (2/2^p) (coarsen (outputAt bin input div c) (6*c-p))

/-- **Source:** Russinoff §18.4, finite normalized quotient and inexact flag.
**Statement:** The word-driven paired calculation with on-the-fly quotient registers agrees with rounding the exact signed quotient, including the inexact flag.
**Proof:** Compare the independently certified truncated output and exactness at the shared grid to the Chapter 18 rounding contract.
**Formalization:** Up to 54 fractional guard-grid bits use at most nine paired cycles, covering all three chapter formats. -/
theorem roundOutput_correct (mode : RoundingMode) (negative : Bool)
    (x d : Rat) (input div : BitVec 71) (dl : 1/2 ≤ d) (dh : d<1) (xl : 0<x) (xh : x<2*d)
    (divRep : d=(div.toNat : Rat)/2^67) (inputRep : x/8=(input.toNat : Rat)/2^67)
    (p : Nat) (limit : p≤54) :
    roundOutput mode negative p (div8Bin d) input div =
      roundGrid mode (2/2^p) (if negative then -(x/d) else x/d) := by
  let c := (p+5)/6
  have bound : c≤9 := by dsimp [c]; omega
  have unit := observed_grid x d c
  let u := (observed x d c).place
  change u*2^(6*c)=1 at unit
  have can := Rat.div_mul_cancel (a := x/d) (b := u) (by grind)
  have atGrid : x/d/u = 2^(6*c)*(x/d) := by grind
  have equiv : outputAt (div8Bin d) input div c = corrected x d c := by
    rw [outputAt_correct _ _ _ _ dl dh xl xh divRep inputRep c bound, corrected_spec _ _ dl dh xl xh]
    change _ = ((x/d/u).floor,decide (x/d/u=((x/d/u).floor : Rat)))
    rw [atGrid]
  rw [← roundedQuotient_correct mode negative x d dl dh xl xh p]
  change roundGuarded _ _ _ (coarsen (outputAt _ _ _ c) _) = _
  rw [equiv]
  rfl

#guard roundOutput .nearestEven false 11 (div8Bin (3/4))
    (BitVec.ofNat 71 (7*2^61)) (BitVec.ofNat 71 (3*2^65)) = ⟨1195/1024, true⟩

#guard roundOutput .nearestEven true 11 (div8Bin (3/4))
    (BitVec.ofNat 71 (3*2^62)) (BitVec.ofNat 71 (3*2^65)) = ⟨-1, false⟩

end FormalArithmetic.Datapath.Radix8
