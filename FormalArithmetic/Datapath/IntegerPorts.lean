import FormalArithmetic.Datapath.IntegerTruncation

/-!
# Connecting 32- and 64-bit operands to the phase-selected divider

Why does $100/7$ need two radix-8 digits after setup? The highest set bits
of 100 and 7 are at positions 6 and 2. Aligning each magnitude's leading
one to bit 63 gives normalized values $100/128$ and $7/8$. The exponent
difference of four means that four more binary positions are needed.
Two radix-8 digits supply six.

The two spare bits explain the final shift. After those digits, the fine
quotient has magnitude $64(100/128)/(7/8)=400/7$, whose floor is 57.
Discarding two low bits gives 14. Restoring the sign after truncating the
magnitude implements truncation toward zero for signed division as well.

An iterative clock is useful only when quotient bits remain to be found.
A zero divisor or a smaller dividend returns zero. A power-of-two divisor
reduces division to a shift. With a dividend at least as large as its divisor
and equal leading exponents, the quotient magnitude is already known to be one.
-/

namespace FormalArithmetic.Datapath.IntegerDivision
open FormalArithmetic.Datapath.Radix8 FormalArithmetic.SRT

private def align64 (a : Nat) := a*2^(63-a.log2)

private theorem align64_range (a : Nat) (pos : 0<a) (fit : a<2^64) :
    2^63≤align64 a ∧ align64 a<2^64 := by
  have e := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr fit
  have ⟨lo,hi⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp (Eq.refl _)
  have l := Nat.mul_le_mul_right (2^(63-a.log2)) lo
  have h := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos (63-a.log2))
  rw [←Nat.pow_add,show a.log2+(63-a.log2)=63 by omega] at l
  rw [←Nat.pow_add,show a.log2+1+(63-a.log2)=64 by omega] at h
  exact ⟨l,h⟩

/-- **Source:** Russinoff §19.3, normalized dividend.
**Definition:** Shift a 64-bit dividend magnitude to a common leading bit and place it in the setup residual.
**Rationale:** One direct setup decision precedes the variable-length loop.
**Formalization:** The 71-bit port has the same fractional scale as the floating-point kernel. -/
def inputPort (a : Nat) := BitVec.ofNat 71 (align64 a)
/-- **Source:** Russinoff §19.3, normalized divisor.
**Definition:** Align a divisor magnitude by its leading one and shift to the shared 71-bit fixed-point port.
**Rationale:** The leading seven bits index the same threshold table as floating-point division.
**Formalization:** Nonzero 64-bit divisors represent a value in the interval from one half up to one. -/
def divisorPort (b : Nat) := BitVec.ofNat 71 (8*align64 b)

/-- **Source:** Russinoff §§19.1–19.4, Theorem 19.1 and Eqs. (19.8)–(19.9).
**Definition:** Divide two magnitudes using the format-independent early outputs or the word-level phase controller and residual-dependent fine floor.
**Rationale:** Leading exponents determine both the number of digits and how many low bits are discarded.
**Formalization:** The running word prefixes already carry the eventual quotient sign; the final magnitude accessor reads them using this known sign. -/
def portMagnitude (neg : Bool) (a b : Nat) : Nat :=
  if b=0 ∨ a<b then 0
  else if b=2^b.log2 then a >>> b.log2
  else if a.log2=b.log2 then 1
  else
    let h := a.log2-b.log2
    let m := (h+2)/3
    let div := divisorPort b
    let s := phaseAt neg (portBin div) (inputPort a) div m ((m+1)/2)
    (fineFloor neg s / 2^(3*m-h)).toNat

private theorem floorNat (a b : Nat) (bn : 0<b) : ((a : Rat)/(b : Rat)).floor=((a/b : Nat) : Int) := by
  have bp := Rat.natCast_pos.mpr bn
  apply Int.le_antisymm
  · have lt : a<(a/b+1)*b := (Nat.div_lt_iff_lt_mul bn).mp (by omega)
    have hr := Rat.natCast_lt_natCast.mpr lt
    rw [Rat.natCast_mul] at hr
    have hf := Rat.floor_lt_iff.mpr ((Rat.div_lt_iff bp).mpr hr); omega
  · apply Rat.le_floor_iff.mpr
    change ((a/b : Nat) : Rat)≤(a : Rat)/(b : Rat)
    have hr := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self a b)
    rw [Rat.natCast_mul] at hr
    apply Rat.le_of_mul_le_mul_right (c:=(b : Rat)) _ bp
    simpa [Rat.div_mul_cancel (Rat.ne_of_gt bp)] using hr

private theorem activePortMagnitude (neg : Bool) (a b : Nat) (ap : 0<a) (bp : 0<b)
    (af : a<2^64) (bf : b<2^64) (le : b.log2≤a.log2) :
    let h := a.log2-b.log2
    let m := (h+2)/3
    let div := divisorPort b
    let s := phaseAt neg (portBin div) (inputPort a) div m ((m+1)/2)
    (fineFloor neg s / 2^(3*m-h)).toNat=a/b := by
  let u := align64 a
  let v := align64 b
  let input := inputPort a
  let div := divisorPort b
  let x : Rat := 8*(u : Rat)/2^67
  let d : Rat := 8*(v : Rat)/2^67
  let h := a.log2-b.log2
  let m := (h+2)/3
  let K := 3*m-h
  have ⟨ul,uh⟩ := align64_range a ap af
  have ⟨vl,vh⟩ := align64_range b bp bf
  change 2^63≤u at ul; change u<2^64 at uh
  change 2^63≤v at vl; change v<2^64 at vh
  have ul' : (2^63 : Rat)≤u := by exact_mod_cast ul
  have uh' : (u : Rat)<2^64 := by exact_mod_cast uh
  have vl' : (2^63 : Rat)≤v := by exact_mod_cast vl
  have vh' : (v : Rat)<2^64 := by exact_mod_cast vh
  have dl : 1/2≤d := by dsimp [d]; grind
  have dh : d<1 := by dsimp [d]; grind
  have xl : 0<x := by dsimp [x]; grind
  have xh : x<2*d := by dsimp [x,d]; grind
  have divRep : d=(div.toNat : Rat)/2^67 := by
    change 8*(v : Rat)/_ = ((BitVec.ofNat 71 (8*v)).toNat : Rat)/_
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*v<2^71), Rat.natCast_mul]; rfl
  have inputRep : x/8=(input.toNat : Rat)/2^67 := by
    change x/8=((BitVec.ofNat 71 u).toNat : Rat)/_
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : u<2^71)]; dsimp [x]; grind
  have al := (Nat.log2_lt (Nat.ne_of_gt ap)).mpr af
  have join : 63-a.log2+h=63-b.log2 := by dsimp [h]; omega
  have alignment : u*2^h*b=v*a := by
    change a*2^(63-a.log2)*2^h*b=b*2^(63-b.log2)*a
    rw [Nat.mul_assoc a,←Nat.pow_add,join]; grind
  have eqR : (u : Rat)*2^h*(b : Rat)=(v : Rat)*(a : Rat) := by exact_mod_cast alignment
  have bp' := Rat.natCast_pos.mpr bp
  have dp : 0<d := by grind
  have sc : h+K=3*m := by dsimp [K,m]; omega
  have pow : (2 : Rat)^h * 2^K = 8^m := by
    have e : (2 : Nat)^h*2^K=8^m := by rw [←Nat.pow_add,sc,Nat.pow_mul]
    exact_mod_cast e
  have nZ := Rat.pow_pos (n:=K) (by decide : (0 : Rat)<2)
  have cancel1 := Rat.div_mul_cancel (a:=x) (b:=d) (by grind)
  have cancel2 := Rat.div_mul_cancel (a:=8^m*(x/d)) (b:=2^K) (by grind)
  have cancel3 := Rat.div_mul_cancel (a:=(a : Rat)) (b:=(b : Rat)) (by grind)
  have final : 8^m*(x/d)/2^K = (a : Rat)/(b : Rat) := by
    dsimp [d,x] at cancel1
    change (8^m*(x/d))/2^K = _
    have scaling : (x/d)*2^h = (a : Rat)/(b : Rat) := by
      change (8*(u : Rat)/2^67)/(8*(v : Rat)/2^67)*2^h = _
      grind
    grind
  have last := completedDigits_last m
  have lim : m≤21 := by dsimp [m,h]; omega
  have obs := fineFloor_correct neg x d dl dh xl xh input div divRep inputRep m ((m+1)/2) (by omega) (by rw [last]; exact lim)
  rw [last] at obs
  have coarser := congrArg Prod.fst (coarsen_spec (8^m*(x/d)) K)
  change (8^m*(x/d)).floor / 2^K = (8^m*(x/d)/2^K).floor at coarser
  change (fineFloor neg (phaseAt neg (portBin div) input div m ((m+1)/2)) / 2^K).toNat = a/b
  rw [portBin_correct div d dl dh divRep,obs,coarser,final,floorNat a b bp]; rfl

/-- **Source:** Russinoff §19.3 and Lemma 19.19, maximum-width quotient case.
**Statement:** The word ports meet the normalized selector bounds. When more than twenty post-setup digits are needed, a non-power divisor normalizes to at least five eighths.
**Proof:** Leading-bit alignment gives the common interval. The long path forces the divisor exponent to be at most two, leaving the four non-power possibilities 3, 5, 6 and 7.
**Formalization:** The stronger long-path bound explains why the 65-bit incremented signed candidate fits before its final shift. -/
theorem integerPortBounds (a b : Nat) (ap : 0<a) (bp : 0<b) (af : a<2^64) (bf : b<2^64)
    (ordinary : b≠2^b.log2) :
    let x : Rat := 8*((inputPort a).toNat : Rat)/2^67
    let d : Rat := ((divisorPort b).toNat : Rat)/2^67
    1/2≤d ∧ d<1 ∧ 0<x ∧ x<1 ∧ x<2*d ∧ ((a.log2-b.log2+2)/3≤20 ∨ 5/8≤d) := by
  let x : Rat := 8*((inputPort a).toNat : Rat)/2^67
  let d : Rat := ((divisorPort b).toNat : Rat)/2^67
  have ⟨al,ah⟩ := align64_range a ap af
  have ⟨bl,bh⟩ := align64_range b bp bf
  have l₁ : (2^63 : Rat)≤align64 a := by exact_mod_cast al
  have l₂ : (2^63 : Rat)≤align64 b := by exact_mod_cast bl
  have h₁ : (align64 a : Rat)<2^64 := by exact_mod_cast ah
  have h₂ : (align64 b : Rat)<2^64 := by exact_mod_cast bh
  have xE : x=8*(align64 a : Rat)/2^67 := by
    dsimp [x,inputPort]; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : align64 a<2^71)]
  have dE : d=8*(align64 b : Rat)/2^67 := by
    dsimp [d,divisorPort]; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*align64 b<2^71),Rat.natCast_mul]; rfl
  change 1/2≤d ∧ d<1 ∧ 0<x ∧ x<1 ∧ x<2*d ∧ _
  refine ⟨by grind,by grind,by grind,by grind,by grind,?_⟩
  by_cases short : (a.log2-b.log2+2)/3≤20
  · exact Or.inl short
  · apply Or.inr
    have maxE := (Nat.log2_lt (Nat.ne_of_gt ap)).mpr af
    have be : b.log2<3 := by omega
    have foot := (Nat.log2_lt (Nat.ne_of_gt bp)).mp be
    have possibilities : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
    rcases possibilities with e|e|e|e|e|e|e <;> subst b
    all_goals first | exact False.elim (ordinary (by decide)) | decide +kernel

/-- **Source:** Russinoff Theorem 19.1, unsigned magnitude for both quotient signs.
**Statement:** On all 64-bit magnitudes the phase-selected word divider computes unsigned division, including division by zero.
**Proof:** Verify the early branches directly; on the active path align each magnitude by its leading bit, recover the scale difference, and drop the surplus digits of the proven fine floor.
**Formalization:** The early power-of-two predicate tests the leading power and equal exponents return one. -/
theorem portMagnitude_correct (neg : Bool) (a b : Nat) (af : a<2^64) (bf : b<2^64) :
    portMagnitude neg a b=a/b := by
  unfold portMagnitude
  split
  · rename_i low; rcases low with rfl|lt
    · simp
    · exact (Nat.div_eq_of_lt lt).symm
  · rename_i active
    have bp : 0<b := by omega
    have ap : 0<a := by omega
    have ⟨bl,_⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt bp)).mp (Eq.refl _)
    have ⟨_,ah⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt ap)).mp (Eq.refl _)
    have le := (Nat.le_log2 (Nat.ne_of_gt ap)).mpr (Nat.le_trans bl (by omega : b≤a))
    split
    · rename_i power; rw [Nat.shiftRight_eq_div_pow]; exact congrArg (a/·) power.symm
    · split
      · rename_i e
        rw [e,Nat.pow_succ] at ah
        have upper : a/b<2 := (Nat.div_lt_iff_lt_mul bp).mpr (by omega)
        have lower : 1≤a/b := (Nat.le_div_iff_mul_le bp).mpr (by omega)
        omega
      · exact activePortMagnitude neg a b ap bp af bf le

/-- **Source:** Russinoff §19.1, Eqs. (19.1)–(19.2).
**Statement:** The extracted magnitude fits the common 64-bit data width in every sign and width mode.
**Proof:** The signed decoding lies between its two signed bounds; the unsigned decoding already has a word bound.
**Formalization:** In 32-bit mode only the upper half of the original port participates. -/
theorem operand_fit (w : BitVec 64) (int32 signed : Bool) : (operand w int32 signed).natAbs<2^64 := by
  have bound (z : Int) (lo : -(2^64)<z) (hi : z<2^64) : z.natAbs<2^64 := by
    cases z with
    | ofNat n => change (n : Int)<2^64 at hi; exact_mod_cast hi
    | negSucc n => simp [Int.natAbs]; omega
  let u := w.extractLsb' 32 32
  have hl := w.le_toInt
  have hh := w.toInt_lt
  have wl := u.le_toInt
  have wh := u.toInt_lt
  have wn := w.isLt
  have un := u.isLt
  unfold operand
  cases int32 <;> cases signed
  · exact wn
  · exact bound w.toInt (by omega) (by omega)
  · exact Nat.lt_trans un (by decide)
  · exact bound u.toInt (by omega) (by omega)

/-- **Source:** Russinoff Theorem 19.1, Eqs. (19.1)–(19.3).
**Definition:** Decode 32- or 64-bit signed or unsigned operands and divide through the early paths or the phase-selected radix-eight machine.
**Rationale:** The 32-bit operation reads the high halves of both ports, and the low 64 output bits represent the signed truncation.
**Formalization:** The iterative path uses the real 71-bit redundant-row updates and truncated estimates, with two 65-bit on-the-fly quotient candidates. -/
def dividePorts (x y : BitVec 64) (int32 signed : Bool) : BitVec 64 :=
  let a := operand x int32 signed
  let b := operand y int32 signed
  let neg := decide (a<0) != decide (b<0)
  let q : Int := portMagnitude neg a.natAbs b.natAbs
  BitVec.ofInt 64 (if neg then -q else q)

/-- **Source:** Russinoff Theorem 19.1, full integer instruction.
**Statement:** Every pair of word inputs and every width and sign selection returns the low 64 bits of the quotient truncated toward zero, with zero for a zero divisor.
**Proof:** Replace the phase-selected kernel by its verified magnitude and use agreement of the integer sign interface and numerical division.
**Formalization:** Covers signed overflow, input masking, bypasses, the short penultimate clock, sign-aware quotient registers and the final shift. -/
theorem dividePorts_correct (x y : BitVec 64) (int32 signed : Bool) :
    dividePorts x y int32 signed = BitVec.ofInt 64 ((operand x int32 signed).tdiv (operand y int32 signed)) := by
  rw [← divide_correct]
  simp only [dividePorts,divide,portMagnitude_correct _ _ _ (operand_fit x _ _) (operand_fit y _ _),magnitude_correct]

#guard dividePorts 100 7 false false = 14
#guard dividePorts (BitVec.ofInt 64 (-100)) 7 false true = BitVec.ofInt 64 (-14)
#guard dividePorts 0x0000006500000001 0x0000000700000000 true true = 14

end FormalArithmetic.Datapath.IntegerDivision
