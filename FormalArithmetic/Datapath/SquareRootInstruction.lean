import FormalArithmetic.Datapath.SquareRootTrace

/-!
# Encoded binary16, binary32 and binary64 square root

Square root moves positive values toward one. For instance, the smallest
positive binary16 subnormal is $2^{-24}$, whose square root $2^{-12}$ is
already normal. That example explains why the input decoder must handle
subnormals even though the positive finite root path can use a normal
output grid. Decode the operand as an integer coefficient on a binary grid. Normal inputs restore the implicit leading bit and use the decoded
exponent. Subnormals carry a smaller integer coefficient on the fixed
minimum-exponent grid. The normalized root accepts either input on one
dyadic grid after factoring out a power of four.

The exponent scale is restored after selecting the rounded significand.
The result always lies in the normal range for positive finite operands of
the same format. Thus this path packs the rounded value and can raise only
inexact. Special and flushed operands follow the shared ISA dispatch.
-/

namespace FormalArithmetic.Datapath.SquareRoot

open FormalArithmetic.Float FormalArithmetic.ISA.Arm

private theorem sigWidth (fmt : Precision) : fmt.format.significandWidth = fmt.format.precision-1 := by
  cases fmt <;> rfl

private theorem implicitFormat (fmt : Precision) : fmt.format.explicit=false := by
  cases fmt <;> rfl

private theorem exp_all (fmt : Precision) :
    (2^fmt.format.exponentWidth : Nat) = 2*(fmt.format.bias+1) := by
  cases fmt <;> decide

private theorem positive_finite_dyadic (fmt : Precision) (f : Fields fmt.format) (x : Rat)
    (pos : 0 < x) (dec : decodeFinite f = some (false,x)) :
    ∃ (coef : Nat) (weight : Int), 0 < coef ∧ coef < 2^fmt.format.precision ∧
      2-(fmt.format.bias : Int)-fmt.format.precision ≤ weight ∧
      weight ≤ (fmt.format.bias : Int)+2-fmt.format.precision ∧
      x = (coef : Rat)*binaryScale weight := by
  have sig : f.significand.toNat < 2^(fmt.format.precision-1) := by
    cases fmt <;> exact f.significand.isLt
  have bits : fmt.format.precision = (fmt.format.precision-1)+1 :=
    by have := fmt.format.precision_ge; omega
  have exp := f.exponent.isLt
  conv at exp => rhs; rw [exp_all]
  have noPseudo : classify f ≠ .pseudoDenormal := classify_ne_pseudo_of_implicit f (implicitFormat fmt)
  cases con : classify f
  all_goals simp only [decodeFinite,con,Option.some.injEq,Prod.mk.injEq] at dec
  all_goals try contradiction
  · exact False.elim (Rat.ne_of_gt pos (Eq.symm dec.2))
  · let n := f.significand.toNat
    let e : Int := 2-(fmt.format.bias : Int)-fmt.format.precision
    have e' : (2 : Int)-fmt.format.precision-fmt.format.bias=e := by dsimp [e]; omega
    obtain ⟨hn,value⟩ := dec
    change (if f.negative then -((n : Rat)*binaryScale
      (2-fmt.format.precision-fmt.format.bias))
      else (n : Rat)*binaryScale (2-fmt.format.precision-fmt.format.bias)) = x at value
    simp only [hn,Bool.false_eq_true,ite_false,e'] at value
    have npos : 0 < n := by
      by_cases h : n=0
      · simp [h] at value
        grind
      · omega
    refine ⟨n,e,npos,?_,by exact Int.le_refl _,?_,value.symm⟩
    · dsimp [n]
      conv => rhs; rw [bits,Nat.pow_succ]
      omega
    · dsimp [e]
      omega
  · let n := 2^(fmt.format.precision-1)+f.significand.toNat
    let e : Int := (f.exponent.toNat : Int)-fmt.format.bias+1-fmt.format.precision
    have hExp : f.exponent ≠ 0 := by
      intro zero
      unfold classify at con
      simp only [zero,ite_true,implicitFormat,Bool.false_and,Bool.false_eq_true,ite_false] at con
      split at con <;> contradiction
    have en : 0 < f.exponent.toNat := by
      by_cases h : f.exponent.toNat=0
      · exact False.elim (hExp (BitVec.eq_of_toNat_eq h))
      · omega
    obtain ⟨hn,value⟩ := dec
    have value2 : (n : Rat)*binaryScale e=x := by
      have V : (if f.negative then -((n : Rat)*binaryScale e)
        else (n : Rat)*binaryScale e) = x := by
        cases fmt <;> exact value
      simpa only [hn,Bool.false_eq_true,ite_false] using V
    refine ⟨n,e,?_,?_,?_,?_,value2.symm⟩
    · dsimp [n]
      have := Nat.two_pow_pos (fmt.format.precision-1)
      omega
    · dsimp [n]
      conv => rhs; rw [bits,Nat.pow_succ]
      omega
    · dsimp [e]
      omega
    · dsimp [e]
      omega

private theorem binaryExponent_nat (n : Nat) (h : 0 < n) :
    binaryExponent (n : Rat) = (n.log2 : Int) := by
  obtain ⟨lo,hi⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt h)).mp (Eq.refl n.log2)
  have pow (k : Nat) : binaryScale (k : Int) = (2^k : Nat) := by
    rw [binaryScale,Rat.zpow_natCast,Rat.natCast_pow]
    rfl
  apply exponent_of_interval (Rat.natCast_lt_natCast.mpr h)
  · rw [pow]
    exact Rat.natCast_le_natCast.mpr lo
  · rw [← Int.natCast_succ,pow]
    exact Rat.natCast_lt_natCast.mpr hi

private theorem sqrt_exponent_range (fmt : Precision) (f : Fields fmt.format) (x : Rat)
    (pos : 0 < x) (dec : decodeFinite f = some (false,x)) :
    minNormalExponent fmt.format + 1 ≤ rootShift x ∧
      rootShift x ≤ (fmt.format.bias : Int) := by
  obtain ⟨n,w,pn,hn,wl,wh,eq⟩ := positive_finite_dyadic fmt f x pos dec
  have en : binaryExponent x = (n.log2 : Int)+w := by
    rw [eq,binaryExponent_scale _ (by exact Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr pn)),
      binaryExponent_nat _ pn]
  have ln : n.log2 < fmt.format.precision := (Nat.log2_lt (Nat.ne_of_gt pn)).mpr hn
  unfold rootShift minNormalExponent
  rw [en]
  cases fmt <;> simp only [Precision.format,halfFormat,singleFormat,doubleFormat,Format.bias] at *
  all_goals omega

/-- **Source:** Russinoff §20.1, Lemma 20.1, normalization.
**Definition:** Compute the integer on the common dyadic grid used by the
positive square-root word datapath.
**Rationale:** Extracting an exponent power of four leaves the radicand
at least one quarter and strictly below one.
**Formalization:** Exact floor serves as the executable conversion to the
integer grid. The correctness theorem shows the conversion discards no information. -/
def normalizedCoefficient (fmt : Precision) (x : Rat) : Int :=
  (rootNormalized x * binaryScale ((fmt.format.precision : Int)+2)).floor

/-- **Source:** Russinoff §20.1, Lemmas 20.1 and 20.2.
**Statement:** Normalizing a positive finite encoding gives an exact coefficient
on the format-specific input grid.
**Proof:** The source significand has at most p bits. After extracting the
even exponent, shifting the remaining binary point requires a nonnegative
integer shift on the coefficient.
**Formalization:** Both normal and subnormal inputs use the same result grid. -/
theorem normalizedCoefficient_exact (fmt : Precision) (f : Fields fmt.format) (x : Rat)
    (pos : 0 < x) (dec : decodeFinite f = some (false,x)) :
    radicand fmt (normalizedCoefficient fmt x) = rootNormalized x := by
  obtain ⟨n,w,pn,hn,_,_,eq⟩ := positive_finite_dyadic fmt f x pos dec
  have en : binaryExponent x = (n.log2 : Int)+w := by
    rw [eq,binaryExponent_scale _ (by exact Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr pn)),
      binaryExponent_nat _ pn]
  have ln : n.log2 < fmt.format.precision := (Nat.log2_lt (Nat.ne_of_gt pn)).mpr hn
  let e := rootShift x
  let p : Int := (fmt.format.precision : Int)+2
  let d := w+p-2*e
  have dnonneg : 0 ≤ d := by
    dsimp [d,e,p,rootShift]
    rw [en]
    omega
  have ncast : (d.toNat : Int) = d := Int.toNat_of_nonneg dnonneg
  have coefficientEq : rootNormalized x * binaryScale p =
      ((n * 2^d.toNat : Nat) : Rat) := by
    have two : binaryScale (2*e) = binaryScale e*binaryScale e := by
      rw [show 2*e=e+e by omega,binaryScale_add]
    have sp : binaryScale (2*e) ≠ 0 := Rat.ne_of_gt (binaryScale_pos _)
    have norm : rootNormalized x * binaryScale (2*e) = x := by
      unfold rootNormalized
      rw [two]
      exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (binaryScale_pos _) (binaryScale_pos _)))
    have nd : binaryScale d = (2^d.toNat : Nat) := by
      rw [← ncast,binaryScale,Rat.zpow_natCast,Rat.natCast_pow]
      rfl
    have adj : binaryScale d * binaryScale (2*e) = binaryScale w * binaryScale p := by
      rw [← binaryScale_add,← binaryScale_add,show d+2*e=w+p by dsimp [d]; omega]
    rw [Rat.natCast_mul,← nd]
    have h : (rootNormalized x * binaryScale p) * binaryScale (2*e) =
        ((n : Rat)*binaryScale d) * binaryScale (2*e) := by
      rw [Rat.mul_assoc _ _ (binaryScale (2*e)),Rat.mul_comm (binaryScale p),
        ← Rat.mul_assoc,norm,eq,Rat.mul_assoc,← adj,← Rat.mul_assoc]
    simpa only [Rat.mul_div_cancel sp] using congrArg (· / binaryScale (2*e)) h
  have restored : binaryScale p * binaryScale (-p) = 1 := by
    rw [← binaryScale_add, Int.add_right_neg]
    decide +kernel
  unfold normalizedCoefficient radicand
  change (↑(rootNormalized x * binaryScale p).floor : Rat)*binaryScale (-p) = _
  rw [coefficientEq]
  simp only [← Rat.intCast_natCast, Rat.floor_intCast]
  rw [Rat.intCast_natCast, ← coefficientEq, Rat.mul_assoc, restored, Rat.mul_one]


private theorem normal_root_range (fmt : Precision) (f : Fields fmt.format) (x : Rat)
    (pos : 0 < x) (dec : decodeFinite f = some (false,x)) (mode : RoundingMode) :
    let y := rootApprox x (fmt.format.precision+1)
    0 < y ∧ binaryScale (minNormalExponent fmt.format) ≤ y.abs ∧
      (roundPrecision mode fmt.format.precision y).value.abs ≤ maxNormal fmt.format := by
  let p := fmt.format.precision
  let E := rootShift x
  let y := rootApprox x (p+1)
  obtain ⟨lo,hi⟩ := sqrt_exponent_range fmt f x pos dec
  obtain ⟨_,_,bottom,top⟩ := rootApprox_range x pos (p+1) (by omega)
  have yp : 0 < y := Std.lt_of_lt_of_le (binaryScale_pos _) bottom
  have ya : y.abs = y := Rat.abs_of_nonneg (Rat.le_of_lt yp)
  have ey : binaryExponent y = E-1 :=
    exponent_of_interval yp bottom (by simpa only [Int.sub_add_cancel] using top)
  refine ⟨yp,?_,?_⟩
  · rw [ya]
    exact Rat.le_trans (binaryScale_le _ _ (by omega)) bottom
  · let s := binaryScale (E-p)
    have grid : (((2 : Int)^p : Int) : Rat)*s=binaryScale E := by
      have two : (((2 : Int)^p : Int) : Rat) = binaryScale (p : Int) := by
        rw [Rat.intCast_pow,binaryScale,Rat.zpow_natCast]
        rfl
      dsimp only [s]
      rw [two,← binaryScale_add,show (p : Int)+(E-(p : Int))=E by omega]
    have cap : binaryScale (fmt.format.bias : Int) ≤ maxNormal fmt.format := by
      cases fmt <;> decide +kernel
    have right := roundGrid_abs_upper mode y s (binaryScale_pos _) (2^p)
      (by rw [grid,ya]; exact top)
    rw [grid] at right
    dsimp only [roundPrecision]
    rw [ey,Int.sub_add_cancel]
    exact Rat.le_trans right (Rat.le_trans (binaryScale_le _ _ hi) cap)

/-- **Source:** Russinoff §20.3, Lemmas 20.11–20.12.
**Definition:** Execute the positive finite word loop, restore the exponent,
and encode the rounded data and inexact flag.
**Rationale:** Positive finite square roots can use the normal output path
even when the input was subnormal.
**Formalization:** The encoder also handles a significand that rounds up
to the next binade. -/
def positiveRoot (fmt : Precision) (status : BitVec 32) (x : Rat) :
    Option (Result fmt.format) :=
  let rounded := finishWords fmt (roundingMode status) (normalizedCoefficient fmt x)
  let y := rounded.value*binaryScale (rootShift x)
  (encodeFinite fmt.format false y).map fun fields =>
    ⟨packFields fields, if rounded.inexact then status ||| BitVec.ofNat 32 16 else status⟩

/-- **Source:** Russinoff §20.3, Theorem 20.1, positive finite path.
**Statement:** The positive word datapath agrees with the Arm normal result
and status for an exact finite input decode.
**Proof:** Apply the aligned word loop theorem, restore the exponent and
use the normal final-result theorem within the representable output range.
**Formalization:** The rounded result and cumulative status agree for binary16,
binary32 and binary64. -/
theorem positiveRoot_correct (fmt : Precision) (status : BitVec 32) (f : Fields fmt.format)
    (x : Rat) (pos : 0 < x) (dec : decodeFinite f = some (false,x)) :
    positiveRoot fmt status x =
      finish fmt status false (rootApprox x (fmt.format.precision+1)) := by
  let p := fmt.format.precision
  let e := rootShift x
  let normalized := rootNormalized x
  let coeff := normalizedCoefficient fmt x
  let mode := roundingMode status
  let y := rootApprox x (p+1)
  let w := finishWords fmt mode coeff
  have gridEq : radicand fmt coeff = normalized := normalizedCoefficient_exact fmt f x pos dec
  obtain ⟨lo,hi⟩ := rootNormalized_bounds x pos
  have N : w = roundPrecision mode p (rootApprox normalized (p+1)) := by
    have h := finishWords_correct fmt mode coeff (by rw [gridEq]; exact lo)
      (by rw [gridEq]; exact hi)
    rw [gridEq] at h
    exact h
  have restore : normalized * binaryScale (2*e) = x := by
    have sq : binaryScale (2*e) = binaryScale e*binaryScale e := by
      rw [show 2*e=e+e by omega,binaryScale_add]
    change (x/(binaryScale e*binaryScale e))*binaryScale (2*e) = x
    rw [sq, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos (binaryScale_pos _) (binaryScale_pos _)))]
  have transfer : y = rootApprox normalized (p+1) * binaryScale e := by
    change rootApprox x (p+1) = _
    conv => lhs; rw [← restore]
    exact rootApprox_restore_scale normalized lo hi e (p+1)
  obtain ⟨yp,low,high⟩ := normal_root_range fmt f x pos dec mode
  have rPos : 0 < rootApprox normalized (p+1) := by
    have a := (rootApprox_range normalized (by grind) (p+1) (by omega)).2.2.1
    exact Std.lt_of_lt_of_le (binaryScale_pos _) a
  have agrees : roundPrecision mode p y = ⟨w.value*binaryScale e,w.inexact⟩ := by
    rw [transfer,roundPrecision_restore_scale mode p _ rPos,N]
  have noOverflow : (w.value*binaryScale e).abs ≤ maxNormal fmt.format := by
    change (roundPrecision mode p y).value.abs ≤ maxNormal fmt.format at high
    rw [agrees] at high
    exact high
  rw [show finish fmt status false y = _ from
    finish_normal fmt status false y _ (Rat.ne_of_gt yp) low agrees noOverflow]
  have sign : decide (y<0) = false := by
    simp [Rat.not_lt.mpr (show 0 ≤ y from Rat.le_of_lt yp)]
  rw [sign]
  rfl

/-- **Source:** Russinoff §20.3, Theorem 20.1.
**Definition:** Encoded multi-precision square root with Arm exception handling.
**Rationale:** Use the verified word loop after the shared input dispatch has
identified a positive finite operand.
**Formalization:** The width follows the format and the result contains updated FPSCR. -/
def squareRootEncoded (fmt : Precision) (r : BitVec 32) (word : BitVec fmt.format.width) :
    Option (Result fmt.format) :=
  squareRootUsing fmt r word (fun s _ x => positiveRoot fmt s x)

/-- **Source:** Russinoff §20.3, Theorem 20.1.
**Statement:** Every raw square-root instruction result agrees with the Arm
reference, including special operands and accumulated exception flags.
**Proof:** Use common special-case handling and the verified positive finite path.
**Formalization:** This is a whole-word result equality for each supported format. -/
theorem squareRootEncoded_correct (fmt : Precision) (r : BitVec 32) (word : BitVec fmt.format.width) :
    squareRootEncoded fmt r word = squareRoot fmt r word :=
  squareRootUsing_correct fmt r word _ (fun s a x h pos => positiveRoot_correct fmt s (unpackFields a) x pos h)

/-- **Source:** Russinoff §20.3, Theorem 20.1, instruction data ports.
**Definition:** Read the operand on the shared 64-bit port and zero-extend
the selected result format onto the same width.
**Rationale:** Binary16 and binary32 occupy the low part of the common operand port.
**Formalization:** The format determines the low-bit slice and leaves FPSCR unchanged
by the data-port resizing. -/
def squareRootOnBus (fmt : Precision) (status : BitVec 32) (operand : BitVec 64) :
    Option (BitVec 64 × BitVec 32) :=
  (squareRootEncoded fmt status (operand.setWidth fmt.format.width)).map
    fun out => (out.data.zeroExtend 64,out.fpscr)

/-- **Source:** Russinoff §20.3, Theorem 20.1.
**Statement:** On the 64-bit port the datapath returns the architecture's
zero-extended result and cumulative status in all three formats.
**Proof:** Apply the encoded instruction theorem before resizing the output data.
**Formalization:** Both paths select the configured low bits of the operand. -/
theorem squareRootOnBus_correct (fmt : Precision) (status : BitVec 32) (operand : BitVec 64) :
    squareRootOnBus fmt status operand =
      (squareRoot fmt status (operand.setWidth fmt.format.width)).map
        fun out => (out.data.zeroExtend 64,out.fpscr) := by
  simp only [squareRootOnBus,squareRootEncoded_correct]

/-!
For binary16, 0x4400 encodes four, and 0x4000 encodes two. The
square root of four is exact, so the status stays clear. The square root
of negative one returns the default NaN and sets the invalid-operation
bit. The same 64-bit port carries the data words for both cases.

```lean
import FormalArithmetic.Datapath.SquareRootInstruction
open FormalArithmetic.Datapath.SquareRoot
#eval (squareRootOnBus .half 0 0x4400).map (fun (d,s) => (d.toNat,s.toNat))
#eval (squareRootOnBus .half 0 0xbc00).map (fun (d,s) => (d.toNat,s.toNat))
```
-/

end FormalArithmetic.Datapath.SquareRoot
