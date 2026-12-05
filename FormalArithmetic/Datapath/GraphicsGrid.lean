import FormalArithmetic.Datapath.GraphicsOutput
import FormalArithmetic.Datapath.GraphicsSaturation

/-!
# The graphics packet's rounding grid

Near zero the spacing between adjacent binary32 values becomes fixed.
Crossing that boundary after cancellation can change which bit counts
as the guard. The packet encodes its position as a 25-bit half-unit count
with room for the guard below a 24-bit normal significand.
When that count is below $2^{24}$, the exponent clamp
pins its unit to $2^{-150}$ and the output grid has spacing $2^{-149}$.
Otherwise the leading bit determines the exact binade of the result,
and its guard bit is again one place below the selected rounding grid.
This connects the quantities exposed by the shifter to the precision and
denormal rounders used by the instruction specification. For the spacing
of binary numbers at this boundary, see [Subnormal number](https://en.wikipedia.org/wiki/Subnormal_number).
-/

set_option autoImplicit false

namespace FormalArithmetic.Datapath

open FormalArithmetic.Float FormalArithmetic.ISA

/-- **Source:** Russinoff Lemmas 22.25–22.28, the normal and subnormal rounding grids.
**Statement:** The half-unit interval and exponent clamp determine the reference
single-precision rounding step.
**Proof:** A low count fixes the subnormal spacing. Otherwise the interval lies
between consecutive powers of two, so the highest retained bit selects the binade.
**Formalization:** The grid theorem applies even when rounding the subnormal interval
carries into the smallest normal. -/
theorem graphicsPacketGrid_correct (mode : RoundingMode) (sumExp : Nat)
    (p : GraphicsRoundPacket) (x : Rat)
    (bounds : let u := (sumExp : Int)-1046-p.shift
      (p.halfUnits.toNat : Rat)*binaryScale u ≤ x.abs ∧
      x.abs < ((p.halfUnits.toNat : Rat)+1)*binaryScale u)
    (floorExp : 896 ≤ sumExp - p.shift)
    (clamp : p.halfUnits.toNat < 2^24 → sumExp - p.shift = 896) :
    roundGrid mode (binaryScale ((sumExp : Int)-1045-p.shift)) x =
      if x.abs < binaryScale (Arm.minNormalExponent singleFormat) then
        roundDenormal mode singleFormat.precision (Arm.minNormalExponent singleFormat) x
      else roundPrecision mode singleFormat.precision x := by
  let n := p.halfUnits.toNat
  let u : Int := (sumExp : Int)-1046-p.shift
  have hlo : (n : Rat)*binaryScale u ≤ x.abs := bounds.1
  have hhi : x.abs < ((n : Rat)+1)*binaryScale u := bounds.2
  have ep : -150 ≤ u := by dsimp [u]; omega
  have s24 : binaryScale (u+24) = ((2^24 : Nat) : Rat)*binaryScale u := by
    rw [Int.add_comm,binaryScale_add,show binaryScale 24 = ((2^24 : Nat) : Rat) by decide +kernel]
  have s25 : binaryScale (u+24+1) = ((2^25 : Nat) : Rat)*binaryScale u := by
    rw [show u+24+1=25+u by omega,binaryScale_add,
      show binaryScale 25 = ((2^25 : Nat) : Rat) by decide +kernel]
  change roundGrid mode (binaryScale ((sumExp : Int)-1045-p.shift)) x =
    if x.abs < binaryScale (-126) then roundDenormal mode 24 (-126) x
    else roundPrecision mode 24 x
  by_cases small : n < 2^24
  · have c := clamp small
    have e : u = -150 := by dsimp [u]; omega
    have hn := Rat.natCast_le_natCast.mpr (show n+1 ≤ 2^24 by omega)
    rw [Rat.natCast_add,Rat.natCast_ofNat] at hn
    have tiny : x.abs < binaryScale (-126) := by
      rw [← show u+24=(-126 : Int) by omega,s24]
      exact Std.lt_of_lt_of_le hhi (Rat.mul_le_mul_of_nonneg_right hn
        (Rat.le_of_lt (binaryScale_pos _)))
    rw [ite_eq_left tiny,roundDenormal]
    congr 2
    dsimp [u] at e
    omega
  · have hn := Rat.natCast_le_natCast.mpr (Nat.le_of_not_gt small)
    have lo : binaryScale (u+24) ≤ x.abs := by
      rw [s24]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt (binaryScale_pos _))) hlo
    have hfit := p.halfUnits.isLt
    have hn' := Rat.natCast_le_natCast.mpr (show n+1 ≤ 2^25 by dsimp [n]; omega)
    rw [Rat.natCast_add,Rat.natCast_ofNat] at hn'
    have hi : x.abs < binaryScale (u+24+1) := by
      rw [s25]
      exact Std.lt_of_lt_of_le hhi (Rat.mul_le_mul_of_nonneg_right hn'
        (Rat.le_of_lt (binaryScale_pos _)))
    have pos := Std.lt_of_lt_of_le (binaryScale_pos _) lo
    have exp : binaryExponent x = u+24 := by
      have e := exponent_of_interval pos lo hi
      have xn : x ≠ 0 := by intro h; rw [h,Rat.abs_zero] at pos; exact Rat.lt_irrefl pos
      simp only [binaryExponent,ite_eq_right xn,ite_eq_right (Rat.ne_of_gt pos),
        Rat.abs_of_nonneg (Rat.le_of_lt pos)] at e ⊢
      exact e
    have normal : ¬x.abs < binaryScale (-126) :=
      Rat.not_lt.mpr (Rat.le_trans (binaryScale_le _ _ (by omega)) lo)
    rw [ite_eq_right normal,roundPrecision,exp]
    congr 2
    dsimp [u]
    omega

/-- **Source:** Russinoff Lemma 22.20 and Theorem 22.1(b).
**Statement:** A graphics packet that reaches exponent field 255 after rounding
selects the architectural overflow word. This includes a rounding carry out
of the largest finite binade.
**Proof:** The pre-increment field is at least 254. In field 254, an exponent
carry raises the rounded coefficient to $2^{24}$. A higher field was already
at or beyond the next binade.
**Formalization:** The hypotheses describe the half-unit interval, its normalization
clamp, and the retained value supplied by the structural rounder. -/
theorem graphicsPacket_overflow (mode : RoundingMode) (z : Bool) (sumExp : Nat)
    (p : GraphicsRoundPacket) (x : Rat)
    (bounds : let u := (sumExp : Int)-1046-p.shift
      (p.halfUnits.toNat : Rat)*binaryScale u ≤ x.abs ∧
      x.abs < ((p.halfUnits.toNat : Rat)+1)*binaryScale u)
    (floorExp : 896 ≤ sumExp - p.shift)
    (clamp : p.halfUnits.toNat < 2^24 → sumExp - p.shift = 896)
    (rounds : graphicsRoundPacketValue mode sumExp p =
      roundGrid mode (binaryScale ((sumExp : Int)-1045-p.shift)) x)
    (sign : p.negative = decide (x < 0))
    (overflow : 255 ≤ graphicsPacketExponent sumExp p +
      (p.halfUnits.toNat / 2 % 2^23 + (graphicsPacketIncrement mode p).toNat) / 2^23) :
    graphicsRound mode z x = graphicsOverflowResult mode p.negative := by
  let n := p.halfUnits.toNat
  let e := graphicsPacketExponent sumExp p
  let f := n / 2 % 2^23
  let inc := (graphicsPacketIncrement mode p).toNat
  let u : Int := (sumExp : Int)-1046-p.shift
  let g : Int := (sumExp : Int)-1045-p.shift
  change 255 ≤ e+(f+inc)/2^23 at overflow
  have fi : f < 2^23 := Nat.mod_lt _ (by decide)
  have incBound : inc ≤ 1 := by unfold inc; cases graphicsPacketIncrement mode p <;> decide
  have emin : 254 ≤ e := by omega
  have nlo : 2^24 ≤ n := by
    unfold e graphicsPacketExponent at emin
    split at emin <;> omega
  have ef : e = sumExp - p.shift - 895 := by
    unfold e graphicsPacketExponent
    rw [ite_eq_left nlo]
  have ge : g = (e : Int)-150 := by dsimp [g]; omega
  have umin : -150 ≤ u := by dsimp [u]; omega
  have normalValue : binaryScale (-126) ≤ x.abs := by
    have unit : binaryScale (-126) ≤ ((2^24 : Nat) : Rat)*binaryScale u := by
      rw [← show binaryScale 24 = ((2^24 : Nat) : Rat) by decide +kernel,← binaryScale_add]
      exact binaryScale_le _ _ (by omega)
    exact Rat.le_trans unit (Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr nlo)
        (Rat.le_of_lt (binaryScale_pos _))) bounds.1)
  have normal : ¬x.abs < binaryScale (Arm.minNormalExponent singleFormat) := Rat.not_lt.mpr normalValue
  have xnz : x ≠ 0 := by
    intro h
    rw [h,Rat.abs_zero] at normalValue
    exact (Rat.not_lt.mpr normalValue) (binaryScale_pos _)
  have nfit := p.halfUnits.isLt
  have highIndex : n / 2 = 2^23+f := by
    have rel := Nat.mod_add_div (n/2) (2^23)
    change f + 2^23*((n/2)/2^23) = n/2 at rel
    have fit : n < 2^25 := nfit
    omega
  have indexLarge : binaryScale 128 ≤ ((n/2+inc : Nat) : Rat)*binaryScale g := by
    by_cases high : 255 ≤ e
    · have cg : ((2^23 : Nat) : Rat)*binaryScale 105 = binaryScale 128 := by decide +kernel
      rw [← cg]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (binaryScale_le _ _ (by omega))
        Rat.natCast_nonneg)
        (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega))
          (Rat.le_of_lt (binaryScale_pos _)))
    · have eq : e=254 := by omega
      have eqg : g=104 := by omega
      have carry : f+inc = 2^23 := by omega
      rw [eqg,show n/2+inc=2^24 by omega]
      decide +kernel
  have hround := graphicsPacketGrid_correct mode sumExp p x bounds floorExp clamp
  rw [ite_eq_right normal,← rounds] at hround
  have val := congrArg Rounded.value hround
  have base := graphicsRoundPacketValue_index mode sumExp p
  change (graphicsRoundPacketValue mode sumExp p).value =
    if p.negative then -(((n/2+inc : Nat) : Rat)*binaryScale g)
    else ((n/2+inc : Nat) : Rat)*binaryScale g at base
  have magnitude : binaryScale 128 ≤ (roundPrecision mode singleFormat.precision x).value.abs := by
    rw [← val,base]
    have mpos : 0 ≤ ((n/2+inc : Nat) : Rat)*binaryScale g :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (binaryScale_pos _))
    cases p.negative <;> simpa only [Bool.false_eq_true,ite_true,ite_false,Rat.abs_neg,
      Rat.abs_of_nonneg mpos] using indexLarge
  have overflowLarge := Std.lt_of_lt_of_le
    (show Arm.maxNormal singleFormat < binaryScale 128 by decide +kernel) magnitude
  unfold graphicsRound graphicsOverflowResult
  erw [ite_eq_right xnz,ite_eq_right normal,ite_eq_left overflowLarge]
  rw [sign]
  rfl

/-- **Source:** Russinoff §§22.4–22.5, the final graphics packing mux.
**Definition:** Pack the incremented coefficient when its exponent remains
finite, or choose the mode-dependent overflow result.
**Rationale:** A carry from the last finite field must bypass ordinary word packing.
**Formalization:** The zero and early tiny paths enter the result mux separately. -/
def graphicsFinishPacket (mode : RoundingMode) (sumExp : Nat) (p : GraphicsRoundPacket) :
    Option (BitVec 32) :=
  let exp := graphicsPacketExponent sumExp p
  let frac := p.halfUnits.toNat/2 % 2^23
  let inc := (graphicsPacketIncrement mode p).toNat
  if exp+(frac+inc)/2^23 < 255 then some (graphicsPack mode sumExp p)
  else graphicsOverflowResult mode p.negative

/-- **Source:** Russinoff Theorem 22.1(b)–(d), normal and subnormal graphics word output.
**Statement:** A nonzero exact sum satisfying the packet interval, sign and rounding
contracts gives the reference word through the structural output mux.
**Proof:** The guard interval determines the normal or subnormal spacing.
An ordinary pack supplies a valid finite encoding. An all-ones exponent selects
the verified overflow endpoint.
**Formalization:** Applies to every graphics rounding mode and to rounding a
subnormal up to the smallest normal. -/
theorem graphicsFinishPacket_correct (mode : RoundingMode) (z : Bool) (sumExp : Nat)
    (p : GraphicsRoundPacket) (x : Rat) (nz : x ≠ 0)
    (bounds : let u := (sumExp : Int)-1046-p.shift
      (p.halfUnits.toNat : Rat)*binaryScale u ≤ x.abs ∧
      x.abs < ((p.halfUnits.toNat : Rat)+1)*binaryScale u)
    (floorExp : 896 ≤ sumExp - p.shift)
    (clamp : p.halfUnits.toNat < 2^24 → sumExp - p.shift = 896)
    (rounds : graphicsRoundPacketValue mode sumExp p =
      roundGrid mode (binaryScale ((sumExp : Int)-1045-p.shift)) x)
    (sign : p.negative = decide (x < 0)) :
    graphicsFinishPacket mode sumExp p = graphicsRound mode z x := by
  unfold graphicsFinishPacket
  dsimp only
  split
  · rename_i finite
    have h := graphicsPack_correct mode sumExp p clamp floorExp finite
    have round := graphicsPacketGrid_correct mode sumExp p x bounds floorExp clamp
    rw [sign, rounds, round] at h
    rw [h]
    by_cases tiny : x.abs < binaryScale (Arm.minNormalExponent singleFormat)
    · rw [ite_eq_left tiny]
      unfold graphicsRound
      erw [ite_eq_right nz,ite_eq_left tiny]
    · rw [ite_eq_right tiny]
      let value := (roundPrecision mode singleFormat.precision x).value
      have fit : value.abs ≤ Arm.maxNormal singleFormat := by
        cases enc : encodeFinite singleFormat (decide (x<0)) value with
        | none =>
          rw [ite_eq_right tiny] at h
          change some (graphicsPack mode sumExp p) =
            (encodeFinite singleFormat (decide (x<0)) value).map packFields at h
          rw [enc] at h
          contradiction
        | some fields =>
          exact decodeFinite_magnitude_le_max fields _ _ (encodeFinite_sound _ _ _ fields enc)
      unfold graphicsRound
      erw [ite_eq_right nz,ite_eq_right tiny,ite_eq_right (Rat.not_lt.mpr fit)]
  · rename_i large
    exact (graphicsPacket_overflow mode z sumExp p x bounds floorExp clamp rounds sign
      (Nat.le_of_not_gt large)).symm

/-- **Source:** Russinoff Theorem 22.1, nonzero normalized graphics branch.
**Statement:** Prepared exponent-ordered inputs produce the same encoded output
as the exact scaled signed sum, including normal, subnormal and overflow results.
**Proof:** Derive the retained interval and sign from bounded alignment, then
compose the selected grid, unknown-order prediction, rounding and packing checks.
**Formalization:** The input contract lists the source's nonsevere case and the
marker and shift side conditions. -/
theorem graphicsPrepared_finish (mode : RoundingMode) (zeroSign : Bool) (large small : BitVec 48)
    (largeExponent smallExponent scale : Int) (sub largeNegative : Bool) (sumExp : Nat)
    (ordered : smallExponent ≤ largeExponent)
    (rebased : (sumExp : Int) = scale + largeExponent + 794) (inRange : 896 ≤ sumExp) :
    let distance := (largeExponent-smallExponent).toNat
    let inputs := graphicsAlignedAddends large small distance sub
    let result := graphicsAlignedMagnitude inputs.1 inputs.2.1 sub largeNegative inputs.2.2
    let packet := graphicsRoundPacket large small distance sumExp sub largeNegative
    let p := (large.toNat : Rat)*binaryScale (scale+largeExponent-302)
    let c := (small.toNat : Rat)*binaryScale (scale+smallExponent-302)
    let sum := if largeNegative then -(if sub then p-c else p+c)
      else (if sub then p-c else p+c)
    result.2.2 = false → result.1.toNat ≠ 0 →
    (sub = true → result.1.toNat = 1 → sumExp ≤ 971) →
    (inputs.2.2 = true → packet.shift ≤ 52) →
    graphicsFinishPacket mode sumExp packet = graphicsRound mode zeroSign sum := by
  intro distance inputs result packet p c sum nonsevere nz marker keep
  obtain ⟨rounds,bounds,nonzero,sign⟩ := graphicsPrepared_details mode large small largeExponent
    smallExponent scale sub largeNegative sumExp ordered rebased inRange nonsevere nz marker keep
  obtain ⟨floorExp,clamp⟩ := graphicsRoundPacket_exponentClamp large small distance sumExp
    sub largeNegative inRange nonsevere nz marker
  exact graphicsFinishPacket_correct mode zeroSign sumExp packet sum nonzero
    bounds floorExp clamp rounds sign

/-- **Source:** Russinoff Theorem 22.1(b), rounding at the largest finite binade.
**Statement:** The exact halfway case past the largest finite encoding rounds up
to infinity in nearest-even mode, and stays finite in toward-zero mode.
**Proof:** The guard bit is one and sticky is clear. An odd retained coefficient
increments only in nearest-even mode here.
**Formalization:** Evaluate both branches of the structural result mux. -/
theorem graphicsOverflowCarry_example :
    let packet : GraphicsRoundPacket := ⟨0x1ffffff,false,false,0⟩
    graphicsFinishPacket .nearestEven 1149 packet = some 0x7f800000 ∧
      graphicsFinishPacket .towardZero 1149 packet = some 0x7f7fffff := by
  decide +kernel

end FormalArithmetic.Datapath
