import FormalArithmetic.Mul.Booth

/-!
# Recoding carry-save and constant multipliers

What if the multiplier is already the sum of two words whose carries
have yet to be propagated? Or a constant that can be encoded when the
circuit is built? Both can feed the same radix-4 row selector. The
interface asks only for digits in the allowed range whose weighted
sum is the multiplier. The two encoders below meet that interface
from a carry-save pair and from two stored bits per constant digit.
-/

namespace FormalArithmetic.Mul

private def chunk {w : Nat} (y : BitVec w) (i : Nat) : Nat :=
  (y.getLsbD (2 * i)).toNat + 2 * (y.getLsbD (2 * i + 1)).toNat

private theorem chunk_bound {w : Nat} (y : BitVec w) (i : Nat) : chunk y i ≤ 3 := by
  unfold chunk
  cases y.getLsbD (2 * i) <;> cases y.getLsbD (2 * i + 1) <;> decide

private theorem lowTwoStep {w : Nat} (y : BitVec w) (i : Nat) :
    ((y.setWidth (2 * (i + 1))).toNat : Int) =
      ((y.setWidth (2 * i)).toNat : Int) + 2 ^ (2 * i) * (chunk y i : Int) := by
  change ((y.setWidth (2 * i + 1 + 1)).toNat : Int) = _
  rw [BitVec.setWidth_succ (i := 2 * i + 1), BitVec.toNat_cons',
    BitVec.setWidth_succ (i := 2 * i), BitVec.toNat_cons']
  simp only [chunk, Nat.shiftLeft_eq, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    Int.pow_succ]
  grind only [Int.mul_comm]

private theorem chunk_zero_of_width {w : Nat} (y : BitVec w) (i : Nat) (h : w ≤ 2 * i) :
    chunk y i = 0 := by
  simp [chunk, BitVec.getLsbD_of_ge, h, show w ≤ 2 * i + 1 by omega]

/-!
## Carry-save input

Let the multiplier be the sum of two words $a$ and $b$. Read two bits
from each word at a time. Write $a_i$ and $b_i$ for the values of those
two-bit chunks. Two one-bit signals $\gamma_i$ and $\delta_i$ account for
the amount passed from the preceding chunk. The first signal is the OR
of the two high bits in the preceding chunk. The second uses a
full-adder carry on its low bits and $\gamma_{i-1}$, gated by agreement of
the high bits. Thus these signals depend on local operand bits.

The digit is
$\psi_i=a_i+b_i+\gamma_i+\delta_i-4(\gamma_{i+1}+\delta_{i+1})$.
The last term cancels the amount included in the next digit after that
digit is multiplied by its weight.

An upstream compressor can provide the multiplier in this redundant
form. Its carry word must already be shifted to the correct weights
when it is supplied as one of $a,b$. Section 9.3, Definition 9.2
specifies `carrySaveDigit`. The output signals for the next group
depend on the current operand bits and $\gamma_i$. Thus each row can
be selected from a bounded window of the original pair.

For low chunks `11` and `11` with no incoming carry, both outgoing
signals are one. The recoder encodes the local total 6 as the digit
$-2$ plus the boundary contribution $4(1+1)$. The identity applies
at every boundary. After $k$ groups, the sum of the two low
$2k$-bit slices is the weighted digit prefix plus
$4^k(\gamma_k+\delta_k)$. An extra group beyond the input width
collects the last boundary contribution into a nonnegative digit.
`carrySaveDigit_bounds` checks the local digit range (Lemma 9.8),
and `carrySave_digits_correct` and `carrySaveDigit_top_nonneg` prove
the two array-level facts used by `correctedCarrySaveRows_correct`
(Lemmas 9.7, 9.9, and 9.10).
-/

private def gamma {w : Nat} (a b : BitVec w) : Nat → Bool
  | 0 => false
  | i + 1 => a.getLsbD (2 * i + 1) || b.getLsbD (2 * i + 1)

private def delta {w : Nat} (a b : BitVec w) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let alo := a.getLsbD (2 * i)
    let blo := b.getLsbD (2 * i)
    let g := gamma a b i
    ((alo && blo) || (alo && g) || (blo && g)) &&
      !(xor (a.getLsbD (2 * i + 1)) (b.getLsbD (2 * i + 1)))

private def carryCount {w : Nat} (a b : BitVec w) (i : Nat) : Int :=
  (gamma a b i).toNat + (delta a b i).toNat

/-- **Source:** Russinoff, §9.3, Definition 9.2.
**Definition:** The radix-4 digit obtained from two words representing a carry-save sum.
**Rationale:** Local carry signals cancel between consecutive digit weights.
**Formalization:** Decode two-bit chunks as natural numbers and subtract the next
column's carry contribution in `Int`. -/
def carrySaveDigit {w : Nat} (a b : BitVec w) (i : Nat) : Int :=
  (chunk a i : Int) + (chunk b i : Int) + carryCount a b i - 4 * carryCount a b (i + 1)

/-- **Source:** Russinoff, §9.3, Lemma 9.8.
**Statement:** Every carry-save digit lies in the radix-4 range $[-2,2]$.
**Proof:** Evaluate the combinations of the four operand bits and two incoming carry bits.
**Formalization:** The 64 combinations of six Boolean values suffice at any word width. -/
theorem carrySaveDigit_bounds {w : Nat} (a b : BitVec w) (i : Nat) :
    -2 ≤ carrySaveDigit a b i ∧ carrySaveDigit a b i ≤ 2 := by
  simp only [carrySaveDigit, chunk, carryCount, gamma.eq_2, delta.eq_2]
  generalize a.getLsbD (2 * i) = al
  generalize a.getLsbD (2 * i + 1) = ah
  generalize b.getLsbD (2 * i) = bl
  generalize b.getLsbD (2 * i + 1) = bh
  generalize gamma a b i = g
  generalize delta a b i = d
  cases al <;> cases ah <;> cases bl <;> cases bh <;> cases g <;> cases d <;> decide

private theorem carryCount_next_zero {w : Nat} (a b : BitVec w) (i : Nat) (h : w ≤ 2 * i) :
    carryCount a b (i + 1) = 0 := by
  simp [carryCount, gamma, delta, BitVec.getLsbD_of_ge, h, show w ≤ 2 * i + 1 by omega]

/-- **Source:** Russinoff, §9.3, Lemma 9.9.
**Statement:** The extra top digit is nonnegative once both operand words have ended.
**Proof:** Its two chunks and next carry count are all zero.
**Formalization:** The upper chunk starts at bit `2 * n`, at or beyond the operand width. -/
theorem carrySaveDigit_top_nonneg {w n : Nat} (a b : BitVec w) (h : w ≤ 2 * n) :
    0 ≤ carrySaveDigit a b n := by
  rw [carrySaveDigit, chunk_zero_of_width a n h, chunk_zero_of_width b n h,
    carryCount_next_zero a b n h]
  simp only [carryCount, Int.natCast_zero, Int.zero_add, Int.mul_zero, Int.sub_zero]
  omega

private theorem carrySave_prefix {w : Nat} (a b : BitVec w) (n : Nat) :
    ((a.setWidth (2 * n)).toNat : Int) + ((b.setWidth (2 * n)).toNat : Int) =
      weightedDigits 2 (carrySaveDigit a b) n + 2 ^ (2 * n) * carryCount a b n := by
  induction n with
  | zero => simp [BitVec.toNat_zero_length, weightedDigits, carryCount, gamma, delta]
  | succ n ih =>
    rw [lowTwoStep a n, lowTwoStep b n, weightedDigits, carrySaveDigit, Nat.mul_succ]
    simp only [Int.pow_add]
    grind

/-- **Source:** Russinoff, §9.3, Lemma 9.7.
**Statement:** The weighted digits recover the exact sum of the two unsigned operands.
**Proof:** The prefix invariant retains its boundary carry, which vanishes above
the extra top digit.
**Formalization:** With `n + 1` digits, the book's input width is `2 * n`. Narrower
widths work by zero extension. -/
theorem carrySave_digits_correct {w n : Nat} (a b : BitVec w) (h : w ≤ 2 * n) :
    weightedDigits 2 (carrySaveDigit a b) (n + 1) = (a.toNat : Int) + (b.toNat : Int) := by
  have hw : w ≤ 2 * (n + 1) := by omega
  have ha := BitVec.toNat_setWidth' (x := a) hw
  have hb := BitVec.toNat_setWidth' (x := b) hw
  have invariant := carrySave_prefix a b (n + 1)
  rw [BitVec.setWidth'_eq hw] at ha hb
  simpa only [ha, hb, carryCount_next_zero a b n h, Int.mul_zero, Int.add_zero] using
    invariant.symm

/-!
For example, the four-bit inputs 15 and 11 give digits $-2,-1,2$,
from lowest to highest. Their weighted sum is
$-2+4(-1)+16(2)=26$. The last digit is present even though both
operands fit within the first two chunks.

```lean
import FormalArithmetic.Mul.Recoding

open FormalArithmetic.Mul
#eval (List.range 3).map (carrySaveDigit (15 : BitVec 4) 11)
#eval weightedDigits 2 (carrySaveDigit (15 : BitVec 4) 11) 3
```
-/

/-!
## Constant multipliers

A two-bit code can represent four signed digits. Codes 0, 1, and 2
represent themselves. Code 3 represents $-1$. When a chunk plus its
incoming carry is 3 or 4, this digit is paired with a carry of 1 to the
next chunk. The code then stores the low two bits of that sum.

The carry can be computed when preparing constants for a read-only
table. To avoid a leftover high carry, require the multiplier to be no
larger than the base-4 number with a 2 in every position. This is
`staticLimit n` for $n$ digits.

The encoder implements Definition 9.3 of §9.4. Read each two-bit
chunk and add the incoming carry. For a total of 0, 1, or 2,
store it and pass on zero. A total of 3 uses code `11` and passes
on one, so the digit and next carry represent $-1+4=3$.
A total of 4 uses code `00` and passes on one. Each code is
therefore a row-select signal with a known value.

For two digits the limit is $22_4=10$. The constant $23_4=11$
would leave a carry beyond those two slots. Both slots would
decode to $-1$, giving $-5$, which needs the missing $+16$ to
recover 11. `staticCodeWord` prepares the stored word once.
`staticCodeWord_slice` and `staticCodeWord_correct` show that
reading the packed slices restores the signed digits and their
weighted value under the limit from Lemmas 9.11–9.13. The data path
in `multiplyStatic` reads each stored slice with `decodeStaticCode`
and passes that selector to the row generator.
-/

private def staticCarry {w : Nat} (y : BitVec w) : Nat → Bool
  | 0 => false
  | n + 1 => decide (3 ≤ chunk y n + (staticCarry y n).toNat)

private def staticTotal {w : Nat} (y : BitVec w) (i : Nat) : Nat :=
  chunk y i + (staticCarry y i).toNat

/-- **Source:** Russinoff, §9.4, Definition 9.3.
**Definition:** Compute the two-bit code for one digit of a constant multiplier.
**Rationale:** The two low bits of the chunk and incoming carry determine its code.
**Formalization:** Conversion to `BitVec 2` retains the number modulo 4. -/
def staticCode {w : Nat} (y : BitVec w) (i : Nat) : BitVec 2 :=
  BitVec.ofNat 2 (staticTotal y i)

/-- **Source:** Russinoff, §9.4, Definition 9.3(c).
**Definition:** Decode the two-bit codes 0, 1, 2, 3 to digits 0, 1, 2, −1.
**Rationale:** The extra code for −1 suffices when the encoding carries forward.
**Formalization:** Use `Int` for the decoded value. -/
def decodeStaticCode (code : BitVec 2) : Int :=
  if code.toNat = 3 then -1 else code.toNat

/-- **Source:** Russinoff, §9.4, Definition 9.3.
**Definition:** The signed digit represented by a constant multiplier's stored code.
**Rationale:** Encoding can be done before evaluating any partial products.
**Formalization:** Compose `staticCode` and `decodeStaticCode`. -/
def staticDigit {w : Nat} (y : BitVec w) (i : Nat) : Int :=
  decodeStaticCode (staticCode y i)

/-- **Source:** Russinoff, §9.4, Lemma 9.11.
**Definition:** The largest multiplier supported by the constant recoding at the given digit count.
**Rationale:** Each base-4 digit of the limit is 2, so carrying never continues past the top.
**Formalization:** Add the next weighted base-4 digit to extend the limit. -/
def staticLimit : Nat → Nat
  | 0 => 0
  | n + 1 => staticLimit n + 2 ^ (2 * n + 1)

private theorem staticLimit_lt (n : Nat) : staticLimit n < 2 ^ (2 * n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [staticLimit, Nat.mul_succ, Nat.pow_add 2 (2 * n) 2, Nat.pow_succ]
    omega

private theorem boolNat_bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

private theorem staticTotal_bound {w : Nat} (y : BitVec w) (i : Nat) : staticTotal y i ≤ 4 := by
  have := chunk_bound y i
  have := boolNat_bound (staticCarry y i)
  unfold staticTotal
  omega

/-- **Source:** Russinoff, §9.4, Definition 9.3(c).
**Statement:** Every constant code decodes to a digit between −1 and 2.
**Proof:** Apply the two-bit range and decode the fourth code separately.
**Formalization:** The input width is 2 and the range is over integers. -/
theorem staticCode_bounds (code : BitVec 2) :
    -1 ≤ decodeStaticCode code ∧ decodeStaticCode code ≤ 2 := by
  have h : code.toNat < 4 := code.isLt
  unfold decodeStaticCode
  split <;> omega

/-- **Source:** Russinoff, §9.4, Definition 9.3(c).
**Statement:** Every constant digit is between −1 and 2.
**Proof:** The stored two-bit code decodes in that range.
**Formalization:** Apply `staticCode_bounds` to the generated code. -/
theorem staticDigit_bounds {w : Nat} (y : BitVec w) (i : Nat) :
    -1 ≤ staticDigit y i ∧ staticDigit y i ≤ 2 :=
  staticCode_bounds (staticCode y i)

private theorem decodeStaticStep (mu : Nat) (bound : mu ≤ 4) :
    (mu : Int) = decodeStaticCode (BitVec.ofNat 2 mu) +
      4 * ((decide (3 ≤ mu)).toNat : Int) := by
  have casesMu : mu = 0 ∨ mu = 1 ∨ mu = 2 ∨ mu = 3 ∨ mu = 4 := by omega
  rcases casesMu with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem staticStep {w : Nat} (y : BitVec w) (n : Nat) :
    (staticTotal y n : Int) = staticDigit y n + 4 * ((staticCarry y (n + 1)).toNat : Int) :=
  decodeStaticStep _ (staticTotal_bound y n)

private theorem static_prefix {w : Nat} (y : BitVec w) (n : Nat) :
    ((y.setWidth (2 * n)).toNat : Int) =
      weightedDigits 2 (staticDigit y) n + 2 ^ (2 * n) * ((staticCarry y n).toNat : Int) := by
  induction n with
  | zero => simp [BitVec.toNat_zero_length, weightedDigits, staticCarry]
  | succ n ih =>
    have step := staticStep y n
    simp only [staticTotal, Int.natCast_add] at step
    rw [lowTwoStep, weightedDigits, Nat.mul_succ, Int.pow_add]
    grind

private theorem staticCarry_false {w : Nat} (y : BitVec w) (n : Nat)
    (bounded : (y.setWidth (2 * n)).toNat ≤ staticLimit n) : staticCarry y n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prefixBound : ((y.setWidth (2 * (n + 1))).toNat : Int) ≤ staticLimit (n + 1) := by
      omega
    rw [lowTwoStep, staticLimit, Int.natCast_add, Int.natCast_pow, Int.pow_succ] at prefixBound
    let weight : Nat := 2 ^ (2 * n)
    change ((y.setWidth (2 * n)).toNat : Int) + (weight : Int) * (chunk y n : Int) ≤
      (staticLimit n : Int) + (weight : Int) * 2 at prefixBound
    have chunkBound := chunk_bound y n
    have carryBound := boolNat_bound (staticCarry y n)
    by_cases small : chunk y n ≤ 1
    · rw [staticCarry, decide_eq_false (by omega)]
    · by_cases two : chunk y n = 2
      · rw [two] at prefixBound
        have lowBound : (y.setWidth (2 * n)).toNat ≤ staticLimit n := by omega
        simp [staticCarry, two, ih lowBound]
      · have three : chunk y n = 3 := by omega
        rw [three] at prefixBound
        have limit : staticLimit n < weight := staticLimit_lt n
        omega

private theorem staticLowValue {w : Nat} (y : BitVec w) (n : Nat)
    (bounded : y.toNat ≤ staticLimit n) : (y.setWidth (2 * n)).toNat = y.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bounded (staticLimit_lt n))]

/-- **Source:** Russinoff, §9.4, Lemmas 9.11 and 9.13.
**Statement:** Under the multiplier bound, the constant digits recover its exact unsigned value.
**Proof:** Use the cutoff to show that there is no high carry, then erase it from the prefix equation.
**Formalization:** The allowed value is expressed by `staticLimit n` for any input width. -/
theorem staticDigits_correct {w n : Nat} (y : BitVec w) (bounded : y.toNat ≤ staticLimit n) :
    weightedDigits 2 (staticDigit y) n = (y.toNat : Int) := by
  have low := staticLowValue y n bounded
  have noCarry := staticCarry_false y n (by rwa [low])
  simpa only [low, noCarry, Bool.toNat_false, Int.natCast_zero, Int.mul_zero, Int.add_zero] using
    (static_prefix y n).symm

/-- **Source:** Russinoff, §9.4, Corollary 9.12.
**Statement:** The last constant digit is nonnegative under the multiplier bound.
**Proof:** No carry leaves the top chunk, so its code cannot be the code for −1.
**Formalization:** Express the top column for `n + 1` digits as `n`. -/
theorem staticDigit_top_nonneg {w n : Nat} (y : BitVec w)
    (bounded : y.toNat ≤ staticLimit (n + 1)) : 0 ≤ staticDigit y n := by
  have low := staticLowValue y (n + 1) bounded
  have noCarry := staticCarry_false y (n + 1) (by rwa [low])
  have step := staticStep y n
  simp only [noCarry, Bool.toNat_false, Int.natCast_zero, Int.mul_zero, Int.add_zero] at step
  omega

private def staticPack {w : Nat} (y : BitVec w) : (n : Nat) → BitVec (2 * n) × Bool
  | 0 => (0, false)
  | n + 1 =>
    let previous := staticPack y n
    let mu := chunk y n + previous.2.toNat
    (((BitVec.ofNat 2 mu) ++ previous.1).cast (by omega), decide (3 ≤ mu))

private theorem staticPack_carry {w : Nat} (y : BitVec w) (n : Nat) :
    (staticPack y n).2 = staticCarry y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [staticPack, staticCarry, ih]

/-- **Source:** Russinoff, §9.4, packed encodings following Lemma 9.13.
**Definition:** Store the first `n` constant digits in a `2 * n`-bit word.
**Rationale:** The multiplication datapath can read the stored codes directly.
**Formalization:** Build the word with a single pass over the chunks, carrying one
Boolean between consecutive steps. -/
def staticCodeWord {w : Nat} (y : BitVec w) (n : Nat) : BitVec (2 * n) :=
  (staticPack y n).1

private theorem staticCodeWord_succ {w : Nat} (y : BitVec w) (n : Nat) :
    staticCodeWord y (n + 1) = (staticCode y n ++ staticCodeWord y n).cast (by omega) := by
  simp only [staticCodeWord, staticPack, staticPack_carry, staticCode, staticTotal]

/-- **Source:** Russinoff, §9.4, packed encodings following Lemma 9.13.
**Statement:** Each two-bit slice of the packed word is the code for that position.
**Proof:** The last code occupies the high slice. Earlier codes lie wholly within
the lower word.
**Formalization:** Extract starting at bit `2 * i` for digit `i`. -/
theorem staticCodeWord_slice {w n i : Nat} (y : BitVec w) (hi : i < n) :
    (staticCodeWord y n).extractLsb' (2 * i) 2 = staticCode y i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [staticCodeWord_succ, BitVec.extractLsb'_cast]
    by_cases last : i = n
    · subst i
      exact BitVec.extractLsb'_append_eq_left
    · rw [BitVec.extractLsb'_append_eq_of_add_le (show 2 * i + 2 ≤ 2 * n by omega)]
      exact ih (by omega)

private theorem weightedDigits_congr (step : Nat) (digit other : Nat → Int) (n : Nat)
    (same : ∀ i, i < n → digit i = other i) :
    weightedDigits step digit n = weightedDigits step other n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weightedDigits, weightedDigits, same n (Nat.lt_succ_self n)]
    rw [ih (fun i hi => same i (Nat.lt_trans hi (Nat.lt_succ_self n)))]

/-- **Source:** Russinoff, §9.4, Lemma 9.13 and the packed encoding that follows it.
**Statement:** Reading and decoding the stored word gives digits that reconstruct the multiplier.
**Proof:** The decoded slice equals the original digit at every position used in the sum.
**Formalization:** Apply `staticCodeWord_slice` inside `weightedDigits`. -/
theorem staticCodeWord_correct {w n : Nat} (y : BitVec w) (bounded : y.toNat ≤ staticLimit n) :
    weightedDigits 2
        (fun i => decodeStaticCode ((staticCodeWord y n).extractLsb' (2 * i) 2)) n =
      (y.toNat : Int) := by
  rw [← staticDigits_correct y bounded]
  apply weightedDigits_congr
  intro i hi
  rw [staticCodeWord_slice y hi]
  rfl

/-!
For the constant 7, the low chunk is 3. Its code remains 3, decoding
to $-1$, and its carry brings the next chunk from 1 to 2. The packed
code is `1011₂` and the decoded value is $-1+4(2)=7$.

```lean
import FormalArithmetic.Mul.Recoding

open FormalArithmetic.Mul
#eval staticCodeWord (7 : BitVec 4) 2
#eval (List.range 2).map (fun i =>
  decodeStaticCode ((staticCodeWord (7 : BitVec 4) 2).extractLsb' (2 * i) 2))
```
-/

end FormalArithmetic.Mul
