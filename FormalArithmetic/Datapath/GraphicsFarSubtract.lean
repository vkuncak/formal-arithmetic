import FormalArithmetic.Datapath.GraphicsGrid

/-!
# Far subtraction on the graphics FMA

How close to zero can a difference come when the exponents are two
places apart? In the graphics adder the two terms have different
origins. The product of two normal binary32 significands, each an
integer in $[2^{23},2^{24}-1]$, has at least $2^{46}$ coefficient
units. The addend reaches the same grid by appending 24 zeros. Both
coefficients are at most $2^{48}-2^{24}$. These endpoints let the
subtractor bound cancellation even at the smallest gap on the far
path.

The aligned adder puts the larger exponent's coefficient on a grid four
times finer. At gap two, its least possible starting value is $2^{48}$,
and the opposing operand can remove at most $2^{48}-2^{24}$. Even this
case retains $2^{24}$ units. A larger gap only lowers the amount removed.
The sign follows the operand at the larger exponent, and normalization to
bit 76 needs at most 52 positions. The adder can thus retain a sticky
bit without shifting it through the guard position.
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float FormalArithmetic.ISA

/-- **Source:** Russinoff §§22.3–22.4, aligned subtraction and Lemmas 22.11 and 22.19.
**Statement:** At a gap of at least two, normal source bounds exclude severe cancellation and leave at least $2^{24}$ retained units. The result sign is the sign of the operand at the larger exponent, and the physical shift is at most 52.
**Proof:** Multiply the target lower bound by the alignment divisor. Apply the floor interval for the actual Han–Carlson output, then use the subtraction LZA theorem to bound its corrected shift.
**Formalization:** The hypotheses admit both orders of the product and the expanded addend. -/
theorem graphicsRoundPacket_farSub_bounds (large small : BitVec 48) (distance sumExp : Nat)
    (negative : Bool) (inRange : 896 ≤ sumExp) (largeNormal : 2^46 ≤ large.toNat)
    (smallUpper : small.toNat ≤ 2^48-2^24) (far : 2 ≤ distance) :
    let inputs := graphicsAlignedAddends large small distance true
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true negative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp true negative
    result.2.2 = false ∧ 2^24 ≤ result.1.toNat ∧ packet.negative = negative ∧ packet.shift ≤ 52 := by
  intro inputs result packet
  let d := 2^distance
  let l := 4*large.toNat
  let s := 4*small.toNat
  let retained := if result.2.2 then 0 else result.1.toNat
  have four : 4 ≤ d := Nat.pow_le_pow_right (by decide : 0 < 2) far
  have coeff : s ≤ (l-2^24)*d := by
    have bound := Nat.mul_le_mul_left (l-2^24) four
    dsimp only [s,l] at *
    omega
  have sum : 2^24*d + (l-2^24)*d = l*d := by
    rw [← Nat.add_mul]
    apply congrArg (· * d)
    dsimp [l]
    omega
  have low : 2^24*d ≤ l*d-s := by omega
  have exactValue : ((l*d : Nat) : Int) - s = ((l*d-s : Nat) : Int) := by
    exact (Int.ofNat_sub (by omega : s ≤ l*d)).symm
  have cert := graphicsAlignedMagnitude_correct large small distance true negative
  change retained*d ≤ (((l*d : Nat) : Int)-s).natAbs ∧
    (((l*d : Nat) : Int)-s).natAbs < (retained+1)*d ∧ _ ∧
    ((((l*d : Nat) : Int)-s) ≠ 0 → result.2.1 = (negative ^^ decide ((((l*d : Nat) : Int)-s)<0))) at cert
  rw [exactValue] at cert
  have floor : 2^24 ≤ retained := by
    have upper := cert.2.1
    change l*d-s < (retained+1)*d at upper
    have strict := Nat.lt_of_le_of_lt low upper
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right strict)
  have severe : result.2.2 = false := by
    cases h : result.2.2
    · rfl
    · simp [retained, h] at floor
  have mag : 2^24 ≤ result.1.toNat := by simpa only [retained,severe, Bool.false_eq_true,ite_false] using floor
  have pos : 0 < l*d - s := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide : 0<2^24) (by omega)) low
  have sign := cert.2.2.2 (by omega)
  have outSign : packet.negative = negative := by
    change result.2.1 = negative
    simpa only [Int.not_lt.mpr (Int.natCast_nonneg _), decide_false, Bool.xor_false] using sign
  have nonzero : result.1.toNat ≠ 0 := by omega
  have sh := graphicsNormalize_subtract large small distance sumExp negative inRange severe nonzero (by intro h; change result.1.toNat = 1 at h; omega)
  change packet.shift = min (sumExp-896) (76-result.1.toNat.log2) at sh
  have top := (Nat.le_log2 nonzero).mpr mag
  have := Nat.min_le_right (sumExp-896) (76-result.1.toNat.log2)
  exact ⟨severe,mag,outSign,by omega⟩

/-- **Source:** Russinoff §22.4, finite far-subtraction path.
**Statement:** The physical packer produces the binary32 rounding of the exact signed difference, for a source exponent gap of at least two and a finite selected output.
**Proof:** The lower bound on the actual aligned magnitude discharges the cancellation and shift conditions. The packet's half-unit interval then identifies the normal or subnormal rounding grid.
**Formalization:** The scale and biased exponents are in the source coordinates. The sign argument belongs to the operand at the higher exponent. -/
theorem graphicsFarSubtract_pack (mode : RoundingMode) (large small : BitVec 48)
    (largeExponent smallExponent scale : Int) (negative : Bool) (sumExp : Nat)
    (far : smallExponent + 2 ≤ largeExponent)
    (rebased : (sumExp : Int) = scale + largeExponent + 794) (inRange : 896 ≤ sumExp)
    (largeNormal : 2^46 ≤ large.toNat) (smallUpper : small.toNat ≤ 2^48-2^24) :
    let distance := (largeExponent-smallExponent).toNat
    let packet := graphicsRoundPacket large small distance sumExp true negative
    let p := (large.toNat : Rat) * binaryScale (scale + largeExponent - 302)
    let c := (small.toNat : Rat) * binaryScale (scale + smallExponent - 302)
    let x := if negative then -(p-c) else p-c
    let k := Arm.minNormalExponent singleFormat
    graphicsPacketExponent sumExp packet +
        (packet.halfUnits.toNat / 2 % 2^23 + (graphicsPacketIncrement mode packet).toNat) / 2^23 < 255 →
    some (graphicsPack mode sumExp packet) = (encodeFinite singleFormat negative
      (if x.abs < binaryScale k then roundDenormal mode singleFormat.precision k x
        else roundPrecision mode singleFormat.precision x).value).map packFields := by
  intro distance packet p c x k finite
  let inputs := graphicsAlignedAddends large small distance true
  let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true negative inputs.2.2
  have ⟨nonsevere,lower,sign,shift⟩ := graphicsRoundPacket_farSub_bounds
    large small distance sumExp negative inRange largeNormal smallUpper (by dsimp [distance]; omega)
  change 2^24 ≤ result.1.toNat at lower
  have nz : result.1.toNat ≠ 0 := by omega
  have marker : true = true → result.1.toNat = 1 → sumExp ≤ 971 := by omega
  have ord : smallExponent ≤ largeExponent := by omega
  have keep := fun (_ : inputs.2.2 = true) => shift
  have encoded := graphicsPrepared_pack mode large small largeExponent smallExponent scale true negative
    sumExp ord rebased inRange nonsevere nz marker keep finite
  change some (graphicsPack mode sumExp packet) = (encodeFinite singleFormat packet.negative
    (roundGrid mode (binaryScale ((sumExp : Int) - 1045 - packet.shift)) x).value).map packFields at encoded
  have window := (graphicsPrepared_result mode large small largeExponent smallExponent scale true negative
    sumExp ord rebased inRange nonsevere nz marker keep).2
  obtain ⟨minExp,clamp⟩ := graphicsRoundPacket_exponentClamp large small distance sumExp true
    negative inRange nonsevere nz marker
  change packet.negative = negative at sign
  rw [graphicsPacketGrid_correct mode sumExp packet x window minExp clamp,sign] at encoded
  exact encoded

/-- **Source:** Russinoff §22.4, binary32 normal operands at the subtraction bound.
**Statement:** At a gap of two, the physical inputs for the smallest normalized product coefficient and the largest expanded addend leave exactly $2^{24}$ units and require all 52 possible normalization positions.
**Proof:** Evaluate the aligned subtraction and leading-zero circuit in Lean's kernel.
**Formalization:** The exponent is high enough for the exponent marker to leave the shift unrestricted. -/
example :
    let large : BitVec 48 := 2^46
    let small : BitVec 48 := (2^24-1)*2^24
    let inputs := graphicsAlignedAddends large small 2 true
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true false inputs.2.2
    result.1.toNat = 2^24 ∧ (graphicsRoundPacket large small 2 1049 true false).shift = 52 := by
  decide +kernel

/-!
## Exact cancellation on the near path

At an exponent gap of zero or one the right alignment divides an integer
multiple of four by one or two. The alignment sticky wire is therefore
clear. An exact difference is zero or leaves at least two units after
alignment. The unit-magnitude special case of the leading-zero predictor
cannot occur on this path, even when almost every leading bit cancels.
-/

/-- **Source:** Russinoff §22.4, Lemmas 22.8, 22.11 and 22.13.
**Statement:** Near subtraction has clear alignment sticky. The all-propagate wire detects exact equality, and unequal inputs give a retained magnitude of at least two units.
**Proof:** The two alignment zeros make the shift exact. The all-propagate test compares the biased words for equality; the magnitude certificate then gives an exact multiple of two.
**Formalization:** Both signs of the difference and both near distances are covered. -/
theorem graphicsNearSubtract_bounds (large small : BitVec 48) (distance : Nat)
    (negative : Bool) (near : distance ≤ 1) :
    let inputs := graphicsAlignedAddends large small distance true
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true negative inputs.2.2
    inputs.2.2 = false ∧
      (result.2.2 = true ↔ large.toNat*2^distance = small.toNat) ∧
      (large.toNat*2^distance ≠ small.toNat → 2 ≤ result.1.toNat) := by
  intro inputs result
  have casesD : distance = 0 ∨ distance = 1 := by omega
  have sticky : inputs.2.2 = false := by
    change decide (4*small.toNat % 2^distance ≠ 0) = false
    rcases casesD with h | h <;> rw [h] <;> simp <;> omega
  have equal : result.2.2 = true ↔ large.toNat*2^distance = small.toNat := by
    let left := BitVec.ofNat 52 (2^51+4*large.toNat)
    let right := BitVec.ofNat 52 (2^51+((4*small.toNat) >>> distance))
    change ((right ^^^ ~~~left) == ~~~(0#52)) = true ↔ _
    rw [beq_iff_eq, ← BitVec.not_inj, BitVec.not_not, BitVec.not_xor_right, BitVec.not_not,
      BitVec.xor_eq_zero_iff, ← BitVec.toNat_inj]
    have lfit : 2^51+4*large.toNat < 2^52 := by have := large.isLt; omega
    have rfit : 2^51+(4*small.toNat) >>> distance < 2^52 := by
      rw [Nat.shiftRight_eq_div_pow]
      have := Nat.div_le_self (4*small.toNat) (2^distance)
      have := small.isLt
      omega
    rw [show left.toNat = 2^51+4*large.toNat from Nat.mod_eq_of_lt lfit]
    rw [show right.toNat = 2^51+((4*small.toNat) >>> distance) from Nat.mod_eq_of_lt rfit]
    rw [Nat.shiftRight_eq_div_pow]
    rcases casesD with h | h <;> rw [h] <;> simp <;> omega
  refine ⟨sticky,equal,?_⟩
  intro unequal
  have severe : result.2.2 = false := Bool.eq_false_iff.mpr (fun h => unequal (equal.mp h))
  have spec := graphicsAlignedMagnitude_correct large small distance true negative
  change _ ∧ _ ∧
    ((if result.2.2 then 0 else result.1.toNat) * 2^distance =
      (((4*large.toNat*2^distance : Nat) : Int)-(4*small.toNat : Nat)).natAbs ↔ inputs.2.2 = false) ∧ _ at spec
  have mag := spec.2.2.1.mpr sticky
  rw [severe] at mag
  rcases casesD with h | h <;> rw [h] at unequal mag <;>
    simp only [Nat.pow_zero,Nat.pow_one,Nat.mul_one,Int.natCast_mul,Int.cast_ofNat_Int,
      ite_false,Bool.false_eq_true] at mag unequal <;> omega

/-- **Source:** Russinoff §§22.2–22.4, exact signed difference.
**Definition:** Scale each ordered term on the source exponent grid and apply the sign of the higher-exponent operand to their difference.
**Rationale:** The lower-exponent operand may still have greater magnitude when the gap is small.
**Formalization:** The two coefficients are unsigned 48-bit inputs. -/
def graphicsSubtractValue (large small : BitVec 48) (le se scale : Int) (negative : Bool) : Rat :=
  let difference := (large.toNat : Rat)*binaryScale (scale+le-302) -
    (small.toNat : Rat)*binaryScale (scale+se-302)
  if negative then -difference else difference

/-- **Source:** Russinoff §22.4, exact cancellation.
**Statement:** At any exponent distance, the signed exact difference is zero precisely when the two unsigned coefficients agree after exponent alignment.
**Proof:** Factor out the positive binary scale at the lower exponent and cancel the common factor of four.
**Formalization:** This predicate can drive the signed-zero result without rounding a nonzero packet. -/
theorem graphicsSubtractValue_zero (large small : BitVec 48) (le se scale : Int) (negative : Bool)
    (ordered : se ≤ le) :
    graphicsSubtractValue large small le se scale negative = 0 ↔
      large.toNat * 2^(le-se).toNat = small.toNat := by
  let d := 2^(le-se).toNat
  let n : Int := ((4*large.toNat*d : Nat) : Int) - (4*small.toNat : Nat)
  have shape := graphicsAlignment_value large small true negative le se scale ordered
  change (if negative then -(n : Rat) else (n : Rat)) * binaryScale (scale+se-304) =
    graphicsSubtractValue large small le se scale negative at shape
  rw [← shape, Rat.mul_eq_zero]
  have base := Rat.ne_of_gt (binaryScale_pos (scale+se-304))
  have ni : n=0 ↔ large.toNat*d=small.toNat := by
    dsimp only [n]
    rw [Nat.mul_assoc]
    omega
  have negZero : -(n : Rat)=0 ↔ n=0 := by rw [← Rat.intCast_neg,Rat.intCast_eq_zero_iff]; omega
  cases negative <;> simp [base,ni,negZero] <;> rfl

private theorem subtractPacket_sign (large small : BitVec 48) (le se scale : Int)
    (negative : Bool) (sumExp : Nat) (ordered : se ≤ le)
    (nz : graphicsSubtractValue large small le se scale negative ≠ 0) :
    (graphicsRoundPacket large small (le-se).toNat sumExp true negative).negative =
      decide (graphicsSubtractValue large small le se scale negative < 0) := by
  let d := 2^(le-se).toNat
  let n : Int := ((4*large.toNat*d : Nat) : Int) - (4*small.toNat : Nat)
  let u := binaryScale (scale+se-304)
  have up := binaryScale_pos (scale+se-304)
  have shape := graphicsAlignment_value large small true negative le se scale ordered
  change (if negative then -(n : Rat) else (n : Rat))*u = graphicsSubtractValue large small le se scale negative at shape
  rw [← shape] at nz ⊢
  have nn : n≠0 := by intro h; rw [h] at nz; cases negative <;> simp_all
  have cert := (graphicsAlignedMagnitude_correct large small (le-se).toNat true negative).2.2.2
  change (n≠0 → (graphicsRoundPacket large small (le-se).toNat sumExp true negative).negative =
    (negative ^^ decide (n<0))) at cert
  rw [cert nn]
  have test (a : Rat) : (a*u<0) ↔ a<0 := by
    calc a*u<0 ↔ a*u<0*u := by rw [Rat.zero_mul]
         _ ↔ a<0 := Rat.mul_lt_mul_right up
  by_cases neg : n<0
  · have h : (n : Rat)<0 := Rat.intCast_lt_intCast.mpr neg
    cases negative <;> simp [test,neg,h] <;> grind
  · have h : 0<(n : Rat) := Rat.intCast_lt_intCast.mpr (by omega : 0<n)
    cases negative <;> simp [test,neg] <;> grind

/-- **Source:** Russinoff §§22.3–22.4 and Theorem 22.1, nonzero subtraction.
**Statement:** A nonzero subtraction satisfying the normalization conditions returns the structural output mux word, including overflow selection, for the exact scaled difference.
**Proof:** Transport the signed numerator through its positive binary scale. The aligned arithmetic theorem supplies rounding and the half-unit interval, and the exponent clamp selects the correct binary32 grid.
**Formalization:** The zero-sign parameter has no restriction because this branch has a nonzero exact difference. -/
theorem graphicsSubtract_finish (mode : RoundingMode) (zeroSign : Bool) (large small : BitVec 48)
    (le se scale : Int) (negative : Bool) (sumExp : Nat) (order : se≤le)
    (rebase : (sumExp : Int)=scale+le+794) (inRange : 896≤sumExp) :
    let distance := (le-se).toNat
    let inputs := graphicsAlignedAddends large small distance true
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true negative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp true negative
    result.2.2=false → result.1.toNat ≠ 0 → (result.1.toNat=1 → sumExp≤971) →
    (inputs.2.2=true → packet.shift≤52) →
    graphicsFinishPacket mode sumExp packet =
      graphicsRound mode zeroSign (graphicsSubtractValue large small le se scale negative) := by
  intro distance inputs result packet severe nz marker keep
  exact graphicsPrepared_finish mode zeroSign large small le se scale true negative sumExp order
    rebase inRange severe nz (fun _ => marker) keep

/-- **Source:** Russinoff §22.4, nonzero subtraction with equal or adjacent exponents.
**Statement:** The complete output mux rounds the exact difference of unequal near terms.
**Proof:** Exact near alignment supplies clear sticky, a nonsevere sum, and at least two units before normalization.
**Formalization:** Either magnitude order, all six rounding modes and the output overflow mux are covered. -/
theorem graphicsNearSubtract_finish (mode : RoundingMode) (zeroSign : Bool) (large small : BitVec 48)
    (le se scale : Int) (negative : Bool) (sumExp : Nat) (order : se≤le)
    (near : le≤se+1) (rebase : (sumExp : Int)=scale+le+794) (inRange : 896≤sumExp)
    (unequal : large.toNat*2^(le-se).toNat ≠ small.toNat) :
    graphicsFinishPacket mode sumExp (graphicsRoundPacket large small (le-se).toNat sumExp true negative) =
      graphicsRound mode zeroSign (graphicsSubtractValue large small le se scale negative) := by
  let d := (le-se).toNat
  let inputs := graphicsAlignedAddends large small d true
  let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true negative inputs.2.2
  obtain ⟨clear, exactness, lower⟩ := graphicsNearSubtract_bounds large small d negative (by dsimp [d]; omega)
  have mag := lower unequal
  change 2 ≤ result.1.toNat at mag
  apply graphicsSubtract_finish mode zeroSign large small le se scale negative sumExp order rebase inRange
  · exact Bool.eq_false_iff.mpr (fun h => unequal (exactness.mp h))
  · change result.1.toNat ≠ 0; omega
  · change result.1.toNat = 1 → sumExp ≤ 971; omega
  · intro sticky
    change inputs.2.2 = true at sticky
    change inputs.2.2 = false at clear
    rw [clear] at sticky
    contradiction


/-- **Source:** Russinoff §22.4, severe cancellation.
**Statement:** On a near subtraction the circuit's all-propagate output is true exactly when the signed scaled input sum is zero.
**Proof:** Compare the two exact integer coefficients on the lower exponent's grid.
**Formalization:** The result is independent of the sign chosen for a zero result. -/
theorem graphicsNearSubtract_zero (large small : BitVec 48) (le se scale : Int) (negative : Bool)
    (order : se≤le) (near : le≤se+1) :
    let distance := (le-se).toNat
    let inputs := graphicsAlignedAddends large small distance true
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true negative inputs.2.2
    result.2.2=true ↔ graphicsSubtractValue large small le se scale negative=0 := by
  intro distance inputs result
  exact (graphicsNearSubtract_bounds large small distance negative (by dsimp [distance]; omega)).2.1.trans
    (graphicsSubtractValue_zero large small le se scale negative order).symm

/-- **Source:** Russinoff §22.4, sign of a nonzero near subtraction.
**Statement:** The signed result wire matches the sign of the exact scaled difference when the all-propagate output is clear.
**Proof:** Near alignment is exact; the numerator determines the sign on the positive scale at the smaller exponent.
**Formalization:** This includes an opposite-sign difference that reverses the exponent-selected operand order. -/
theorem graphicsNearSubtract_sign (large small : BitVec 48) (le se scale : Int) (negative : Bool)
    (order : se≤le) (near : le≤se+1) :
    let distance := (le-se).toNat
    let inputs := graphicsAlignedAddends large small distance true
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true negative inputs.2.2
    result.2.2=false → result.2.1=decide (graphicsSubtractValue large small le se scale negative<0) := by
  intro distance inputs result clear
  apply subtractPacket_sign large small le se scale negative 0 order
  intro zero
  have tr := (graphicsNearSubtract_zero large small le se scale negative order near).mpr zero
  change result.2.2=true at tr
  rw [clear] at tr
  contradiction

/-- **Source:** Russinoff §22.4 and Theorem 22.1, far subtraction.
**Statement:** The structural result mux for opposite signs at a gap of at least two returns the graphics reference, including selection of the overflow endpoint.
**Proof:** At least $2^{24}$ aligned units remain. The physical shift and sign satisfy the complete output theorem.
**Formalization:** Finite output is decided by the mux itself. -/
theorem graphicsFarSubtract_finish (mode : RoundingMode) (zeroSign : Bool) (large small : BitVec 48)
    (le se scale : Int) (negative : Bool) (sumExp : Nat) (far : se+2≤le)
    (rebase : (sumExp : Int)=scale+le+794) (inRange : 896≤sumExp)
    (largeNormal : 2^46≤large.toNat) (smallUpper : small.toNat≤2^48-2^24) :
    graphicsFinishPacket mode sumExp (graphicsRoundPacket large small (le-se).toNat sumExp true negative) =
      graphicsRound mode zeroSign (graphicsSubtractValue large small le se scale negative) := by
  let d := (le-se).toNat
  let inputs := graphicsAlignedAddends large small d true
  let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 true negative inputs.2.2
  have ⟨clear,lower,_,shift⟩ := graphicsRoundPacket_farSub_bounds large small d sumExp negative
    inRange largeNormal smallUpper (by dsimp [d]; omega)
  change 2^24≤result.1.toNat at lower
  exact graphicsSubtract_finish mode zeroSign large small le se scale negative sumExp (by omega)
    rebase inRange clear (by change result.1.toNat≠0; omega) (by change result.1.toNat=1 → sumExp≤971; omega)
    (fun _ => shift)

end FormalArithmetic.Datapath
