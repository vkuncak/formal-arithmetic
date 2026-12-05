import FormalArithmetic.Datapath.IntegerIncrement
import FormalArithmetic.Datapath.PowerOfTwo19

/-!
# The signed integer divider from operand magnitude to output word

What word should a signed divider write for $-100/7$? Truncation toward
zero gives $-14$, even though the mathematical floor is $-15$. Here the
two post-setup digits are produced together. The final selector accounts
for the residual and the bits discarded at the output shift, returning the
64-bit two's-complement encoding of $-14$. The first checked example below
exercises that entire path.

Width and sign controls choose the meaning of the input ports. The same
normalized radix-8 selector handles both 32- and 64-bit operands. On the
iterative path, the leading exponents differ and the divisor is not a power
of two, so there is a last decision from which to form the incremented
candidate. Immediate results obey the same word contract. A zero divisor
gives zero, and dividing the most negative 64-bit integer by $-1$ gives a
mathematical quotient of $2^{63}$. Its low 64 bits reproduce the input
pattern. The examples check this overflow encoding too.
-/

namespace FormalArithmetic.Datapath.IntegerDivision
open FormalArithmetic.Datapath.Radix8 FormalArithmetic.SRT

private def signedNat (neg : Bool) (q : Nat) : BitVec 64 :=
  BitVec.ofInt 64 (if neg then -(q : Int) else (q : Int))

/-- **Source:** Russinoff §§19.1–19.4, Theorem 19.1.
**Definition:** Choose early results from magnitudes and the power detector or run the normalized variable-length controller into its signed three-quotient output selector.
**Rationale:** All remaining active cases have a final clock whose increment and lost-bit decision can be read from the registered words.
**Formalization:** The power indication is an input wire, so the numerical pipeline can be verified separately from its detector. -/
def signedPortResult (neg power : Bool) (a b : Nat) : BitVec 64 :=
  if b=0 ∨ a<b then 0
  else if power then signedNat neg (a >>> b.log2)
  else if a.log2=b.log2 then signedNat neg 1
  else
    let h := a.log2-b.log2
    let m := (h+2)/3
    let div := divisorPort b
    terminalSigned neg (portBin div) (inputPort a) div m (3*m-h)

/-- **Source:** Russinoff Theorem 19.1 and Lemmas 19.16–19.20.
**Statement:** A correct power indication and two word-sized magnitudes suffice for the signed three-candidate implementation to return the encoded truncation.
**Proof:** Select the short branches directly. For ordinary operands, the normalization bounds close the terminal signed-word proof and the magnitude theorem supplies the integer quotient.
**Formalization:** The numerical endpoint includes the special single-decision case, the penultimate skip, and both signs. -/
theorem signedPortResult_correct (neg power : Bool) (a b : Nat) (af : a<2^64) (bf : b<2^64)
    (powerOK : power=true ↔ b=2^b.log2) :
    signedPortResult neg power a b = BitVec.ofInt 64 (if neg then -((a/b : Nat) : Int) else ((a/b : Nat) : Int)) := by
  rw [←portMagnitude_correct neg a b af bf]
  unfold signedPortResult portMagnitude
  by_cases early : b=0 ∨ a<b
  · simp only [early,ite_true]; cases neg <;> rfl
  simp only [early,ite_false,powerOK]
  split
  · rfl
  split
  · rfl
  rename_i diff
  have np : b≠2^b.log2 := by assumption
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have ⟨bl,_⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt bp)).mp (Eq.refl _)
  have le := (Nat.le_log2 (Nat.ne_of_gt ap)).mpr (Nat.le_trans bl (by omega : b≤a))
  let input := inputPort a
  let div := divisorPort b
  let x : Rat := 8*(input.toNat : Rat)/2^67
  let d : Rat := (div.toNat : Rat)/2^67
  let h := a.log2-b.log2
  let m := (h+2)/3
  have ⟨dl,dh,xl,xu,xh,long⟩ := integerPortBounds a b ap bp af bf np
  change 1/2≤d at dl; change d<1 at dh; change 0<x at xl; change x<1 at xu
  change x<2*d at xh; change m≤20 ∨ 5/8≤d at long
  have al := (Nat.log2_lt (Nat.ne_of_gt ap)).mpr af
  have mp : 0<m := by dsimp [m,h]; omega
  have lim : m≤21 := by dsimp [m,h]; omega
  have wid : 3*m-h≤2 := by dsimp [m]; omega
  change terminalSigned neg (portBin div) input div m (3*m-h) = _
  have bin := portBin_correct div d dl dh rfl
  have sign := terminalSigned_correct neg x d dl dh xl xu xh input div rfl (by dsimp [x]; grind) m (3*m-h) mp lim long wid
  change terminalSigned neg (portBin div) input div m (3*m-h) =
    BitVec.ofInt 64 (if neg then -(((fineFloor neg (phaseAt neg (portBin div) input div m ((m+1)/2)) / 2^(3*m-h)).toNat : Nat) : Int)
      else (((fineFloor neg (phaseAt neg (portBin div) input div m ((m+1)/2)) / 2^(3*m-h)).toNat : Nat) : Int))
  rw [bin]; exact sign

/-- **Source:** Russinoff Theorem 19.1, encoded instruction interface.
**Definition:** Run the six-stage signed power detector, decoded operand early paths and variable-latency divider with its three-candidate signed final selector.
**Rationale:** Signed and unsigned 32- and 64-bit instructions share one residual and quotient datapath.
**Formalization:** The exact detector reads the appropriately masked divisor port, including the signed transition pattern. -/
def divideInstruction (x y : BitVec 64) (int32 signed : Bool) : BitVec 64 :=
  let a := operand x int32 signed
  let b := operand y int32 signed
  let neg := decide (a<0) != decide (b<0)
  signedPortResult neg (detectorPort y int32 signed) a.natAbs b.natAbs

/-- **Source:** Russinoff Theorem 19.1.
**Statement:** For all instruction encodings the bit-level detector, phase-estimate kernel, increment and signed final selector return the low 64 bits of the truncating integer quotient.
**Proof:** Substitute the proved power detector and the signed word-output theorem, then identify the signed result with the independent integer division specification.
**Formalization:** Covers all bit patterns, both widths, both sign modes, the overflow encoding and a zero result on division by zero. -/
theorem divideInstruction_correct (x y : BitVec 64) (int32 signed : Bool) :
    divideInstruction x y int32 signed = BitVec.ofInt 64 ((operand x int32 signed).tdiv (operand y int32 signed)) := by
  rw [←divide_correct]
  simp only [divideInstruction,divide,signedPortResult_correct _ _ _ _ (operand_fit x _ _) (operand_fit y _ _)
    (detectorPort_correct y int32 signed),magnitude_correct]

#guard divideInstruction (BitVec.ofInt 64 (-100)) 7 false true = BitVec.ofInt 64 (-14)
#guard divideInstruction 0xffffffffffffffff 5 false false = 3689348814741910323
#guard divideInstruction 0x8000000000000000 0xffffffffffffffff false true = 0x8000000000000000
#guard divideInstruction 0x0000006500000001 0x0000000700000000 true true = 14

end FormalArithmetic.Datapath.IntegerDivision
