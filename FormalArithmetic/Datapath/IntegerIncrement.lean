import FormalArithmetic.Datapath.IntegerPorts

/-!
# The incremented quotient candidate and the final signed selection

A carry out of the last retained digit could otherwise ripple through
the entire quotient just as the divider is ready to retire. The final
paired clock prepares three adjacent quotient candidates. The ordinary
and decremented candidates already come from on-the-fly digit append. To add
one *retained* unit before discarding $K$ low bits, the incremented candidate
adds $2^K$ in the low two radix-8 digits. Their signed sum is between $-35$
and $40$, so a negative sum takes the predecessor prefix and a nonnegative
sum takes the ordinary prefix. Appending its low six bits then needs no
carry propagation across the old 65-bit quotient.

If the result is negative, the lost bits and residual sign determine whether
the incremented candidate is required to truncate toward zero. Positive
results can require the predecessor instead. Once the candidate has been
chosen the final operation is a signed right shift.
-/

namespace FormalArithmetic.Datapath.IntegerDivision
open FormalArithmetic.Datapath.Radix8 FormalArithmetic.SRT

/-- **Source:** Russinoff §19.3, Lemma 19.16 and the final paired cycle.
**Definition:** Produce the incremented word by adding the retained unit to the two low signed digits and concatenating the six-bit suffix with the selected old prefix.
**Rationale:** Only the suffix can require a small addition; older digits can be selected as a whole word.
**Formalization:** Multiplication by 64 followed by insertion of a bounded six-bit suffix expresses the concatenation. -/
def incrementPair (q qm : BitVec 65) (k l : Int) (extra : Nat) : BitVec 65 :=
  let suffix := 8*k+l+2^extra
  (if suffix<0 then qm else q)*64 + BitVec.ofInt 65 (suffix%64)

/-- **Source:** Russinoff Lemma 19.16, incremented quotient on the paired path.
**Statement:** The prefix-selection construction produces the signed two-digit quotient plus the retained unit modulo 65 bits.
**Proof:** Bound the signed suffix within one six-bit block; a negative suffix borrows one block exactly.
**Formalization:** The proof applies to both operand signs and all three possible excess-bit counts. -/
theorem incrementPair_correct (q k l : Int) (extra : Nat) (klo : -4≤k) (khi : k≤4)
    (llo : -4≤l) (lhi : l≤4) (width : extra≤2) :
    incrementPair (BitVec.ofInt 65 q) (BitVec.ofInt 65 (q-1)) k l extra =
      BitVec.ofInt 65 (8*(8*q+k)+l+2^extra) := by
  have pn := Nat.pow_le_pow_right (by decide : 0<2) width
  have p : (2 : Int)^extra ≤ 4 := by exact_mod_cast pn
  have low : 0<(2 : Int)^extra := Int.pow_pos (by decide)
  unfold incrementPair
  dsimp only
  split
  · change BitVec.ofInt 65 (q-1)*BitVec.ofInt 65 64 + _=_
    rw [←BitVec.ofInt_mul,←BitVec.ofInt_add]; congr 1; omega
  · change BitVec.ofInt 65 q*BitVec.ofInt 65 64 + _=_
    rw [←BitVec.ofInt_mul,←BitVec.ofInt_add]; congr 1; omega

private def signedK (neg : Bool) (k : Int) := if neg then -k else k

/-- **Source:** Russinoff §19.3, the terminal-cycle incremented candidate.
**Definition:** Derive the incremented candidate directly from the prior quotient pair and the current clock's selected digits.
**Rationale:** A paired clock concatenates a suffix; a terminal one-decision clock occurs only for the short initial case.
**Formalization:** The one-decision path adds the retained unit to the newly appended word as in the source. -/
def phaseIncrement (neg pair : Bool) (bin : Fin 64) (div : BitVec 71) (s : PhaseRegs) (extra : Nat) : BitVec 65 :=
  let k := div8Digit bin (directEstimate s.rows.pos s.rows.neg).toInt
  if pair then
    let l := div8Digit bin (predictedEstimate s.rows.olderPos s.rows.olderNeg div s.rows.olderDigit.toInt k).toInt
    incrementPair s.quot s.minus (signedK neg k) (signedK neg l) extra
  else
    (wordDigit s.quot s.minus (signedK neg k)).1 + BitVec.ofNat 65 (2^extra)

private theorem inc_consistent (neg pair : Bool) (bin : Fin 64) (div : BitVec 71) (s : PhaseRegs)
    (extra : Nat) (width : extra≤2) (q : Int) (h : s.quot=BitVec.ofInt 65 q) (hm : s.minus=BitVec.ofInt 65 (q-1)) :
    phaseIncrement neg pair bin div s extra = (phaseStep neg pair bin div s).quot+BitVec.ofInt 65 (2^extra) := by
  let k := div8Digit bin (directEstimate s.rows.pos s.rows.neg).toInt
  let l := div8Digit bin (predictedEstimate s.rows.olderPos s.rows.olderNeg div s.rows.olderDigit.toInt k).toInt
  have kleg : -4≤k ∧ k≤4 := legalDigit _ _
  have lleg : -4≤l ∧ l≤4 := legalDigit _ _
  let a := signedK neg k
  let b := signedK neg l
  have abnd : -4≤a ∧ a≤4 := by dsimp [a,signedK]; split <;> omega
  have bbnd : -4≤b ∧ b≤4 := by dsimp [b,signedK]; split <;> omega
  cases pair
  · change _+BitVec.ofNat 65 (2^extra)=_+BitVec.ofInt 65 (2^extra)
    have eqn : BitVec.ofNat 65 (2^extra) = BitVec.ofInt 65 (2^extra) := by
      rw [←BitVec.ofInt_natCast,Int.natCast_pow]; rfl
    rw [eqn]; rfl
  · change incrementPair s.quot s.minus a b extra =
      (wordDigit (wordDigit s.quot s.minus a).1 (wordDigit s.quot s.minus a).2 b).1 + _
    rw [h,hm,incrementPair_correct q a b extra abnd.1 abnd.2 bbnd.1 bbnd.2 width,
      wordDigit_eq _ a abnd.1 abnd.2,wordDigit_eq _ b bbnd.1 bbnd.2,←BitVec.ofInt_add]

/-- **Source:** Russinoff §19.4, Theorem 19.1 final selection.
**Definition:** Select the incremented, decremented or ordinary signed quotient, then arithmetic-shift away the extra bits.
**Rationale:** A negative result with lost bits needs an increment to truncate toward zero; a positive result with negative remainder uses the predecessor.
**Formalization:** The word remainder sign and low quotient bits drive the branch. -/
def selectSigned (neg : Bool) (extra : Nat) (s : PhaseRegs) (inc : BitVec 65) : BitVec 64 :=
  let remNeg := decide ((s.rows.pos-s.rows.neg).toInt<0)
  let lost := decide (s.quot.toInt%2^extra≠0)
  let w := if neg && (lost || remNeg) then inc else if !neg && remNeg then s.minus else s.quot
  (w.sshiftRight extra).setWidth 64

private theorem shiftResult (w : BitVec 65) (k : Nat) :
    (w.sshiftRight k).setWidth 64 = BitVec.ofInt 64 (w.toInt/2^k) := by
  have sh : (w.sshiftRight k).toInt=w.toInt/2^k := by
    simp only [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow,Int.natCast_pow,Int.cast_ofNat_Int]
  rw [←sh]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofInt,BitVec.toInt]
  have h := (w.sshiftRight k).isLt
  split <;> omega

/-- **Source:** Russinoff §§19.3–19.4, Lemmas 19.16, 19.19–19.20.
**Statement:** The signed lost-bit output selection equals the signed version of truncating the corrected magnitude.
**Proof:** Decode all three signed candidates on their legal range; split on the at most two dropped bits, the quotient sign and the remainder sign.
**Formalization:** The width hypotheses describe the signed candidate bounds established for the active integer operand range. -/
theorem selectSigned_correct (neg : Bool) (extra : Nat) (s : PhaseRegs) (inc : BitVec 65)
    (width : extra≤2) (q : Int) (lo : 0≤q) (hi : q+4<2^64)
    (raw : s.quot=BitVec.ofInt 65 (if neg then -q else q))
    (pred : s.minus=BitVec.ofInt 65 ((if neg then -q else q)-1))
    (plus : inc=s.quot+BitVec.ofInt 65 (2^extra)) :
    selectSigned neg extra s inc =
      BitVec.ofInt 64 (if neg then -(fineFloor neg s/2^extra) else fineFloor neg s/2^extra) := by
  have k1 : (2 : Int)^extra≤4 := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) width
  have k2 : 0<(2 : Int)^extra := Int.pow_pos (by decide)
  let base := if neg then -q else q
  have bl : -(2^64)+1 ≤ base := by dsimp [base]; split <;> omega
  have bh : base+4<2^64 := by dsimp [base]; split <;> omega
  change s.quot=BitVec.ofInt 65 base at raw
  change s.minus=BitVec.ofInt 65 (base-1) at pred
  have decodedQ : s.quot.toInt=base := by rw [raw]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have decodedM : s.minus.toInt=base-1 := by rw [pred]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have decodedP : inc.toInt=base+2^extra := by
    rw [plus,raw,←BitVec.ofInt_add]; exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  have pos : (if neg then -s.quot else s.quot)=BitVec.ofInt 65 q := by
    rw [raw]; dsimp [base]; cases neg <;> simp [BitVec.ofInt_neg]
  have readQ : (((BitVec.ofInt 65 q).toNat : Nat) : Int)=q := by simp only [BitVec.toNat_ofInt]; omega
  unfold selectSigned fineFloor
  rw [shiftResult,pos,readQ]
  simp only [decodedQ,apply_ite BitVec.toInt,decodedP,decodedM]
  apply congrArg (BitVec.ofInt 64)
  have casesK : extra=0 ∨ extra=1 ∨ extra=2 := by omega
  rcases casesK with k|k|k <;> subst extra <;> cases neg <;> dsimp [base]
  all_goals repeat' split
  all_goals simp_all <;> omega

/-- **Source:** Russinoff §§19.3–19.4, end of the last iterative cycle.
**Definition:** Read both quotient words at the terminal edge and form the incremented quotient from the actual previous edge and the final one- or two-digit schedule.
**Rationale:** The final choice among three words occurs after the last residual sign is known.
**Formalization:** A positive demand of post-setup digits implies the terminal edge has a predecessor. -/
def terminalSigned (neg : Bool) (bin : Fin 64) (input div : BitVec 71) (m extra : Nat) : BitVec 64 :=
  let c := (m+1)/2
  let prev := phaseAt neg bin input div m (c-1)
  let pair := decide (completedDigits m c = completedDigits m (c-1)+2)
  selectSigned neg extra (phaseAt neg bin input div m c) (phaseIncrement neg pair bin div prev extra)

private theorem prefix_width (m : Nat) (x d rem : Rat) (q : Int) (dl : 1/2≤d) (_dh : d<1)
    (xl : 0<x) (xu : x<1) (xh : x<2*d) (lim : m≤21) (long : m≤20 ∨ 5/8≤d)
    (lo : -(4/7*d)≤rem) (hi : rem≤4/7*d) (inv : (8 : Rat)^m*x=(q : Rat)*d+rem) :
    0≤q ∧ q+4<2^64 := by
  let k := (8 : Rat)^m
  have kp : 0<k := Rat.pow_pos (by decide)
  have dp : 0<d := by grind
  have high : k≤(8 : Rat)^21 := by dsimp [k]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0<8) lim
  change k*x=(q : Rat)*d+rem at inv
  have lowQ : ((-1 : Int) : Rat)<(q : Rat) := by
    apply Rat.lt_of_mul_lt_mul_right (c:=d) _ (Rat.le_of_lt dp)
    have := Rat.mul_pos kp xl; grind
  have top : (q : Rat)+4<2^64 := by
    rcases long with short|large
    · have kh : k≤(8 : Rat)^20 := by dsimp [k]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0<8) short
      have lt := Rat.mul_lt_mul_of_pos_left xh kp
      apply Rat.lt_of_mul_lt_mul_right (c:=d) _ (Rat.le_of_lt dp)
      have maxMul := Rat.mul_le_mul_of_nonneg_right kh (Rat.le_of_lt dp)
      grind
    · have lt := Rat.mul_lt_mul_of_pos_left xu kp
      apply Rat.lt_of_mul_lt_mul_right (c:=d) _ (Rat.le_of_lt dp)
      grind
  constructor
  · have := Rat.intCast_lt_intCast.mp lowQ; omega
  · apply Rat.intCast_lt_intCast.mp
    simpa only [Rat.intCast_add,Rat.intCast_pow,Rat.intCast_ofNat] using top

/-- **Source:** Russinoff §19.4, Lemmas 19.16–19.20 and the final branching of Theorem 19.1.
**Statement:** Given normalized integer ports, the actual terminal clock's three-quotient and lost-bit circuit returns the signed truncated magnitude.
**Proof:** The phase invariant supplies both words at the terminal edge and the predecessor at the previous edge. The integer divisor bound ensures the three candidates decode in signed range; apply the signed selection theorem.
**Formalization:** Twenty-one post-setup digits and up to two discarded bits cover the whole supported integer range. -/
theorem terminalSigned_correct (neg : Bool) (x d : Rat) (dl : 1/2≤d) (dh : d<1)
    (xl : 0<x) (xu : x<1) (xh : x<2*d) (input div : BitVec 71)
    (dr : d=(div.toNat : Rat)/2^67) (ir : x/8=(input.toNat : Rat)/2^67)
    (m extra : Nat) (nonzero : 0<m) (limit : m≤21) (long : m≤20 ∨ 5/8≤d) (width : extra≤2) :
    let s := phaseAt neg (div8Bin d) input div m ((m+1)/2)
    let q : Int := (fineFloor neg s / 2^extra).toNat
    terminalSigned neg (div8Bin d) input div m extra = BitVec.ofInt 64 (if neg then -q else q) := by
  let c := (m+1)/2
  let prev := phaseAt neg (div8Bin d) input div m (c-1)
  let s := phaseAt neg (div8Bin d) input div m c
  let pair := decide (completedDigits m c=completedDigits m (c-1)+2)
  let inc := phaseIncrement neg pair (div8Bin d) div prev extra
  have active : c≤(m+1)/2 := Nat.le_refl _
  have cpos : 0<c := by dsimp [c]; omega
  have last : completedDigits m c=m := completedDigits_last m
  obtain ⟨q,math,rep,eqn,raw,pred⟩ := phaseAt_correct neg x d dl dh xl xh input div dr ir m c active
  rw [last] at eqn
  have bounds := prefix_width m x d math.remainder q dl dh xl xu xh limit long rep.1 rep.2.1 eqn
  obtain ⟨q0,_,_,_,p0,m0⟩ := phaseAt_correct neg x d dl dh xl xh input div dr ir m (c-1) (by omega)
  have next : phaseStep neg pair (div8Bin d) div prev=s := by
    dsimp [s,prev,pair]
    have e : c=c-1+1 := by omega
    conv => rhs; rw [e]; unfold phaseAt
    congr 2; rw [←e]
  have plus : inc=s.quot+BitVec.ofInt 65 (2^extra) := by
    rw [←next]; exact inc_consistent neg pair _ _ prev extra width _ p0 m0
  have out := selectSigned_correct neg extra s inc width q bounds.1 bounds.2 raw pred plus
  have floorEq := fineFloor_correct neg x d dl dh xl xh input div dr ir m c active (by rw [last]; exact limit)
  change fineFloor neg s=_ at floorEq
  have fpos : 0≤fineFloor neg s := by
    rw [floorEq]
    apply Rat.le_floor_iff.mpr
    have := Rat.mul_pos (Rat.pow_pos (n:=completedDigits m c) (by decide : (0 : Rat)<8))
      ((Rat.lt_div_iff (show 0<d by grind)).mpr (show 0*d<x by grind))
    grind
  have positive : (0 : Int)<2^extra := Int.pow_pos (by decide)
  have z := Int.ediv_nonneg fpos (Int.le_of_lt positive)
  let v := fineFloor neg s / 2^extra
  change selectSigned neg extra s inc = BitVec.ofInt 64 (if neg then -((v.toNat : Nat) : Int) else (v.toNat : Int))
  have vz : (v.toNat : Int)=v := Int.toNat_of_nonneg z
  rw [vz]; exact out

end FormalArithmetic.Datapath.IntegerDivision
