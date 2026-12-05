import FormalArithmetic.Datapath.Multiply64

/-!
# The 29-row binary64 Booth compressor

Adding 29 shifted rows with ordinary adders would repeatedly propagate
carries across a wide word. A three-input compressor replaces three rows
with two of the same total weight. Repeating this reduction leaves a sum
row and a carry row for one final carry-propagating addition. Section 16.2
starts with 27 Booth rows for the stored fractions and two more for the
implicit leading bits. Its network contains 27 such compressor cells.

The two outputs of a cell can take different routes. For example, the
first cell receives partial products 0, 1 and 2. Its carry joins two other
carry outputs, while its sum joins two other sums. As in Chapter 8, a carry
bit has twice the weight of the sum bit in the matching column. The source
timing labels describe the relative combinational arrival of the outputs.
All 27 cells here are combinational.

To check the wiring, give every input bit its final column weight before
following its path. Row zero starts in column zero, row $i>0$ starts in
column $2(i-1)$, and both implicit-bit rows start in column 52. Addition
modulo $2^{106}$ suffices since higher columns cannot affect a product bit.
The interface retains the source's 57-bit partial products, its 52-bit
first correction and its 53-bit second correction.
[Companion multiplier circuit](https://github.com/acl2/acl2/blob/d95664e8840621fa4797315bd0012e52b96e6095/books/projects/arm/second/fmul64/fmul64.pc#L174-L477)

Wallace's short paper illustrates the principle behind parallel reduction
with grouped partial products and a final addition. Wikipedia diagrams the
idea column by column. The particular routing above comes from §16.2.
[A Suggestion for a Fast Multiplier](https://doi.org/10.1109/PGEC.1964.263830) ·
[Open reprint](https://www.ece.ucdavis.edu/~vojin/CLASSES/EEC280/Web-page/papers/Arithmetic/Wallace_mult.pdf) ·
[Wallace tree](https://en.wikipedia.org/wiki/Wallace_tree)
-/

namespace FormalArithmetic.Datapath.BoothTree64
open FormalArithmetic

/-- **Source:** Russinoff §16.2, the fmul64 compressor.
**Definition:** A statically connected tree of three-input, two-output compressors.
**Rationale:** Consuming three distinct active wires and returning two reduces the active count by one.
**Formalization:** The second and third indices address the wires left after earlier selections. -/
inductive Network : Nat → Type where
  | pair : Network 2
  | cell {n : Nat} (a : Fin (n+3)) (b : Fin (n+2)) (c : Fin (n+1)) (rest : Network (n+2)) : Network (n+3)

private def step {w : Nat} (a b c : Nat) (rows : List (BitVec w)) : List (BitVec w) :=
  let restB := rows.eraseIdx a
  let restC := restB.eraseIdx b
  let t := Add.compress3 (rows.getD a 0) (restB.getD b 0) (restC.getD c 0)
  t.1 :: (t.2 <<< 1) :: restC.eraseIdx c

/-- **Source:** Russinoff §16.2 and Lemma 8.7.
**Definition:** Evaluate the compressor wiring on rows with a common column origin.
**Rationale:** A compressor yields parity and a left-shifted majority word, preserving the modular sum.
**Formalization:** The active list only supplies names for wires. The two remaining words feed the final adder. -/
def Network.eval {w n : Nat} : Network n → List (BitVec w) → BitVec w × BitVec w
  | .pair, rows => (rows.getD 0 0, rows.getD 1 0)
  | .cell a b c tail, rows => tail.eval (step a b c rows)

private theorem select_sum {w : Nat} (rows : List (BitVec w)) (k : Nat) :
    rows.getD k 0 + (rows.eraseIdx k).sum = rows.sum := by
  induction rows generalizing k with
  | nil => simp
  | cons a tail ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change tail.getD k 0 + (a + (tail.eraseIdx k).sum) = a + tail.sum
      rw [← ih k]
      ac_rfl

private theorem cell_sum {w : Nat} (x y z : BitVec w) :
    (Add.compress3 x y z).1 + ((Add.compress3 x y z).2 <<< 1) = x+y+z := by
  have h := congrArg (BitVec.ofNat w) (Add.compress3_correct x y z)
  have shift (v : BitVec w) : BitVec.ofNat w (2*v.toNat) = v <<< 1 := by
    rw [show 2*v.toNat = v.toNat <<< 1 by simp [Nat.shiftLeft_eq, Nat.mul_comm]]
    apply BitVec.eq_of_toNat_eq
    simp
  simpa only [shift, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] using h.symm

private theorem step_sum {w : Nat} (a b c : Nat) (rows : List (BitVec w)) :
    (step a b c rows).sum = rows.sum := by
  simp only [step, List.sum_cons, ← BitVec.add_assoc, cell_sum]
  rw [BitVec.add_assoc _ _ ((List.eraseIdx _ _).sum), select_sum, BitVec.add_assoc, select_sum, select_sum]

/-- **Source:** Russinoff §16.2, Lemma 16.1, and §8.1, Lemma 8.7.
**Statement:** The tree's two output words represent the sum of all its inputs modulo the word width.
**Proof:** The three selected entries are distinct because each is removed before the next selection. One compressor conserves their weighted sum, and induction covers all remaining cells.
**Formalization:** The proof works at every width, including the binary64 multiplier's 106 columns. -/
theorem Network.eval_sum {w n : Nat} (net : Network n) (rows : List (BitVec w)) (len : rows.length = n) :
    (net.eval rows).1 + (net.eval rows).2 = rows.sum := by
  induction net generalizing rows with
  | pair =>
    cases rows with
    | nil => simp at len
    | cons a tail =>
      cases tail with
      | nil => simp at len
      | cons b tail =>
        have ht : tail = [] := List.length_eq_zero_iff.mp (by simpa using len)
        subst tail
        simp [Network.eval, List.getD]
  | @cell n a b c rest ih =>
    have la : a.val < rows.length := by rw [len]; exact a.isLt
    have lb : b.val < (rows.eraseIdx a).length := by rw [List.length_eraseIdx_of_lt la, len]; exact b.isLt
    have lc : c.val < ((rows.eraseIdx a).eraseIdx b).length := by
      rw [List.length_eraseIdx_of_lt lb, List.length_eraseIdx_of_lt la, len]
      exact c.isLt
    rw [Network.eval, ih, step_sum]
    simp only [step, List.length_cons, List.length_eraseIdx_of_lt lc, List.length_eraseIdx_of_lt lb,
      List.length_eraseIdx_of_lt la, len]
    omega

/-- **Source:** Russinoff §16.2 and the fmul64 companion model's compress function.
**Definition:** Its 27 cells in topological order. Each comment gives the two source output names and all three input connections.
**Rationale:** Put a new sum and its weighted carry first in the active list, preserving the relative order of all other wires. The offsets below therefore identify distinct existing wires.
**Formalization:** Source-local shifts are incorporated into each wire's column origin. The count index checks the size of each cell's active input set. -/
def topology : Network 29 :=
  .cell 0 0 0 <| -- t2pp0s, t1pp0c from pp[0], pp[1], pp[2]
  .cell 2 2 2 <| -- t2pp1s, t1pp1c from pp[3], pp[4], pp[5]
  .cell 4 4 4 <| -- t2pp2s, t1pp2c from pp[6], pp[7], pp[8]
  .cell 6 6 6 <| -- t2pp3s, t1pp3c from pp[9], pp[10], pp[11]
  .cell 8 8 8 <| -- t2pp4s, t1pp4c from pp[12], pp[13], pp[14]
  .cell 10 10 10 <| -- t2pp5s, t1pp5c from pp[15], pp[16], pp[17]
  .cell 12 12 12 <| -- t2pp6s, t1pp6c from pp[18], pp[19], pp[20]
  .cell 14 14 14 <| -- t2pp7s, t1pp7c from pp[21], pp[22], pp[23]
  .cell 16 16 16 <| -- t2pp8s, t1pp8c from pp[24], pp[25], pp[26]
  .cell 17 15 13 <| -- t3pp0s, t2pp0c from t1pp0c, t1pp1c, t1pp2c
  .cell 13 11 9 <| -- t3pp1s, t2pp1c from t1pp3c, t1pp4c, t1pp5c
  .cell 9 7 5 <| -- t3pp2s, t2pp2c from t1pp6c, t1pp7c, t1pp8c
  .cell 14 13 12 <| -- t4pp0s, t3pp0c from t2pp0s, t2pp1s, t2pp2s
  .cell 13 12 11 <| -- t4pp1s, t3pp1c from t2pp3s, t2pp4s, t2pp5s
  .cell 12 11 10 <| -- t4pp2s, t3pp2c from t2pp6s, t2pp7s, t2pp8s
  .cell 11 9 7 <| -- t4pp3s, t3pp3c from t2pp0c, t2pp1c, t2pp2c
  .cell 10 9 8 <| -- t5pp0s, t4pp0c from t3pp0s, t3pp1s, t3pp2s
  .cell 9 7 5 <| -- t5pp1s, t4pp1c from t3pp0c, t3pp1c, t3pp2c
  .cell 9 9 5 <| -- t4pp4s, t4pp2c from ia, ib, t3pp3c
  .cell 1 2 3 <| -- t6pp0s, t5pp0c from t4pp2c, t4pp1c, t4pp0c
  .cell 2 7 6 <| -- t6pp1s, t5pp1c from t4pp4s, t4pp0s, t4pp1s
  .cell 5 4 3 <| -- t7pp0s, t6pp0c from t5pp0s, t5pp1s, t5pp0c
  .cell 6 5 3 <| -- t6pp2s, t6pp1c from t4pp2s, t4pp3s, t5pp1c
  .cell 5 4 0 <| -- t8pp0s, t7pp0c from t6pp0s, t6pp1s, t6pp2s
  .cell 3 1 2 <| -- t9pp0s, t7pp1c from t7pp0s, t7pp0c, t6pp0c
  .cell 1 2 1 <| -- t9pp1s, t9pp0c from t7pp1c, t6pp1c, t8pp0s
  .cell 2 0 0 <| -- t11pp0s, t10pp0c from t9pp0s, t9pp1s, t9pp0c
  .pair

/-- **Source:** Chapter 16, §16.2.
**Definition:** Place the 27 partial products and the two implicit-bit corrections into the 106-column product array.
**Rationale:** The twenty-seventh row has offset 50 and the two correction rows start two columns higher.
**Formalization:** Convert or zero-extend first, then shift in the output width. -/
def alignedRows (pp : Fin 27 → BitVec 57) (ia : BitVec 52) (ib : BitVec 53) : List (BitVec 106) :=
  List.ofFn (fun i => (pp i).zeroExtend 106 <<< (2*(i.val-1))) ++ [ia.zeroExtend 106 <<< 52, ib.zeroExtend 106 <<< 52]

/-- **Source:** Chapter 16, §16.2, companion function compress.
**Definition:** Evaluate the complete tree on the source's row interface.
**Rationale:** The two outputs can be held in redundant form or combined by a final adder.
**Formalization:** Both outputs already carry their final column weights. -/
def compress (pp : Fin 27 → BitVec 57) (ia : BitVec 52) (ib : BitVec 53) : BitVec 106 × BitVec 106 :=
  topology.eval (alignedRows pp ia ib)

/-- **Source:** Russinoff §16.2, compression step of Lemma 16.1.
**Statement:** For every possible assignment to all 29 source inputs, the final register-width sum is the sum of the aligned input rows.
**Proof:** The fixed circuit has 29 inputs and every cell preserves the represented modular value.
**Formalization:** The result applies independently of Booth recoding. -/
theorem compress_correct (pp : Fin 27 → BitVec 57) (ia : BitVec 52) (ib : BitVec 53) :
    (compress pp ia ib).1 + (compress pp ia ib).2 = (alignedRows pp ia ib).sum :=
  topology.eval_sum _ (by simp [alignedRows])

/-!
## The one's-complement Booth rows

For a slice with high, middle, and low bits $h,m,l$, the recoded digit is
$l+m-2h$. A disagreement between the lower two bits selects the fraction;
when they agree, a disagreement with the high bit selects twice the
fraction. The high bit asks for a 53-bit one's complement. In particular,
the slice `111` selects zero and complements it to 53 ones. Its correction
still matters. The next row carries the preceding sign bit into the column
needed to turn that one's complement into a two's-complement contribution.
-/

private abbrev yword (b : BitVec 52) := b.setWidth 54
private def signBit (b : BitVec 52) (i : Nat) := (yword b).getLsbD (2*i+1)
private def midBit (b : BitVec 52) (i : Nat) := (yword b).getLsbD (2*i)
private def prevBit (b : BitVec 52) : Nat → Bool
  | 0 => false
  | i+1 => signBit b i

private def payload (a : BitVec 52) (lo mid hi : Bool) : Nat :=
  let chosen := if lo != mid then a.toNat else if mid != hi then 2*a.toNat else 0
  if hi then 2^53-1-chosen else chosen

private def rowNat (a b : BitVec 52) (i : Nat) : Nat :=
  let high := signBit b i
  let mux := payload a (prevBit b i) (midBit b i) high
  if i = 0 then mux + (if high then 2^53 + 2^54 else 2^55)
  else 4*mux + (prevBit b i).toNat + (if high then 0 else 2^55) + (if i < 26 then 2^56 else 0)

/-- **Source:** Chapter 16, §16.2 and computeProduct's pp array.
**Definition:** Select, complement and sign-correct one 57-bit partial-product row.
**Rationale:** The first and last rows have distinct constant high-bit patterns. Later rows supply their predecessor's correction.
**Formalization:** The multiplier gains two leading zeros so that all 27 three-bit windows can be read at the same width. -/
def partialProduct (a b : BitVec 52) (i : Fin 27) : BitVec 57 :=
  BitVec.ofNat 57 (rowNat a b i.val)

private theorem payload_bound (a : BitVec 52) (lo mid hi : Bool) : payload a lo mid hi < 2^53 := by
  have := a.isLt
  cases lo <;> cases mid <;> cases hi <;> simp [payload] <;> omega

private theorem row_bound (a b : BitVec 52) (i : Nat) : rowNat a b i < 2^57 := by
  have hm := payload_bound a (prevBit b i) (midBit b i) (signBit b i)
  have hp : (prevBit b i).toNat ≤ 1 := by cases prevBit b i <;> decide
  unfold rowNat
  dsimp only
  repeat' split
  all_goals omega

private theorem local_value (a b : BitVec 52) (i : Nat) :
    ((payload a (prevBit b i) (midBit b i) (signBit b i) : Nat) : Int) + (signBit b i).toNat =
      (a.toNat : Int)*Mul.radix4Digit (yword b) i + 2^53 * (signBit b i).toNat := by
  have form : Mul.radix4Digit (yword b) i =
      (prevBit b i).toNat + ((midBit b i).toNat : Int) - 2*(signBit b i).toNat := by
    cases i <;> rfl
  rw [form]
  generalize prevBit b i = l
  generalize midBit b i = m
  generalize signBit b i = h
  have bound := a.isLt
  cases l <;> cases m <;> cases h <;> simp [payload] <;> omega

private def prefixSum (a b : BitVec 52) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum a b n + rowNat a b n * 2^(2*(n-1))

private theorem row_zero (a b : BitVec 52) :
    (rowNat a b 0 : Int) = a.toNat * Mul.radix4Digit (yword b) 0 + 2^55 - (signBit b 0).toNat := by
  have hm := local_value a b 0
  simp only [rowNat, ite_true]
  cases h : signBit b 0 <;> simp_all <;> omega

private theorem row_succ (a b : BitVec 52) (i : Nat) :
    (rowNat a b (i+1) : Int) = 4 * (a.toNat * Mul.radix4Digit (yword b) (i+1)) +
      2^55 + (if i+1 < 26 then 2^56 else 0) + (signBit b i).toNat - 4*(signBit b (i+1)).toNat := by
  have hm := local_value a b (i+1)
  simp only [rowNat, Nat.succ_ne_zero, ite_false, Int.natCast_add, Int.natCast_mul, prevBit] at *
  by_cases top : i+1 < 26 <;> simp only [top, ite_false, ite_true] <;> cases h : signBit b (i+1) <;> simp_all <;> omega

private theorem prefix_value (a b : BitVec 52) (i : Nat) (limit : i < 26) :
    (prefixSum a b (i+1) : Int) = a.toNat * Mul.weightedDigits 2 (Mul.radix4Digit (yword b)) (i+1) +
      (2 : Int)^(2*i) * (2^55 - (signBit b i).toNat) := by
  induction i with
  | zero =>
    have h := row_zero a b
    simp [prefixSum, Mul.weightedDigits] at h ⊢
    omega
  | succ i ih =>
    have prev := ih (by omega)
    have row := row_succ a b i
    have lt : i+1 < 26 := limit
    simp only [lt, ite_true] at row
    change ((prefixSum a b (i+1) + rowNat a b (i+1) * 2^(2*i) : Nat) : Int) = _
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, prev, row]
    conv => rhs; rw [Mul.weightedDigits]
    rw [show 2*(i+1) = 2*i + 2 by omega, Int.pow_add]
    grind only

private theorem generated_sum (a b : BitVec 52) :
    prefixSum a b 27 = a.toNat*b.toNat + 2^106 := by
  have prev := prefix_value a b 25 (by decide)
  have row := row_succ a b 25
  have top : signBit b 26 = false := by
    unfold signBit yword
    simp
  have digits := Mul.radix4_unsigned (n := 27) b (by decide)
  change Mul.weightedDigits 2 (Mul.radix4Digit (yword b)) 27 = (b.toNat : Int) at digits
  rw [Mul.weightedDigits] at digits
  change ((prefixSum a b 26) + rowNat a b 26 * 2^50) = _
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, prev, row]
  simp only [top, Bool.toNat_false, Int.natCast_zero, Int.mul_zero, Int.sub_zero,
    show ¬ 25+1 < 26 by decide, ite_false, Int.add_zero] at *
  grind only

private theorem align {w : Nat} (v : BitVec w) (k : Nat) :
    v.zeroExtend 106 <<< k = BitVec.ofNat 106 (v.toNat * 2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  exact Nat.mod_mul_mod _ _ _

private theorem array_prefix (a b : BitVec 52) (n : Nat) :
    (List.ofFn (fun i : Fin n => BitVec.ofNat 106 (rowNat a b i * 2^(2*(i.val-1))))).sum =
      BitVec.ofNat 106 (prefixSum a b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ_last, List.sum_append, List.sum_singleton]
    change _ + BitVec.ofNat 106 (rowNat a b n * 2^(2*(n-1))) = _
    simp only [Fin.val_castSucc]
    rw [ih, ← BitVec.ofNat_add, prefixSum]

/-- **Source:** Russinoff §16.2, Lemma 16.1.
**Statement:** Adding the 27 source partial products at their respective offsets gives the product of the two stored fractions modulo the 106-bit width.
**Proof:** Sum the Booth digit identity. Each predecessor-sign correction cancels the preceding complement's missing unit. The accumulated high padding is exactly 2^106, and the final sign bit is zero.
**Formalization:** The bit-vector theorem retains the public array interface and removes only the high padding column. -/
theorem partialProducts_correct (a b : BitVec 52) :
    (List.ofFn (fun i : Fin 27 => (partialProduct a b i).zeroExtend 106 <<< (2*(i.val-1)))).sum =
      BitVec.ofNat 106 (a.toNat*b.toNat) := by
  have eq (i : Fin 27) : (partialProduct a b i).zeroExtend 106 <<< (2*(i.val-1)) =
      BitVec.ofNat 106 (rowNat a b i * 2^(2*(i.val-1))) := by
    rw [align, partialProduct, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (row_bound ..)]
  simp only [eq, array_prefix, generated_sum, BitVec.ofNat_add]
  exact BitVec.add_zero _

private def hiddenA (b : BitVec 52) (an : Bool) := if an then b else 0
private def hiddenB (a : BitVec 52) (an bn : Bool) := BitVec.cons (an && bn) (if bn then a else 0)

/-- **Source:** Russinoff §16.2, computeProduct.
**Definition:** Generate all Booth and implicit-bit rows, compress them according to the 27-cell network and combine its two final words.
**Rationale:** The first correction supplies the product of A's leading bit and B's fraction. The second carries the other cross term and both leading bits' product.
**Formalization:** A true normal flag sets the operand's restored leading bit. Output is a 106-bit product word. -/
def computeProduct (a b : BitVec 52) (an bn : Bool) : BitVec 106 :=
  let (sum, carry) := compress (partialProduct a b) (hiddenA b an) (hiddenB a an bn)
  sum + carry

/-- **Source:** Russinoff §16.2, Lemma 16.1.
**Statement:** The exact 27-cell compressor tree on the source Booth rows agrees with the previously verified binary64 significand product for every fraction and pair of leading bits.
**Proof:** The physical Booth rows give the fraction product, and the two remaining rows give the weighted cross terms. Expand the product of restored significands at each leading-bit combination.
**Formalization:** Equality of the 106-bit words transfers the exact product theorem to the concrete topology. -/
theorem computeProduct_correct (a b : BitVec 52) (an bn : Bool) :
    computeProduct a b an bn = Datapath.product53 a b an bn := by
  have eq := compress_correct (partialProduct a b) (hiddenA b an) (hiddenB a an bn)
  change (compress _ _ _).1 + (compress _ _ _).2 = _
  rw [eq, alignedRows, List.sum_append, List.sum_cons, List.sum_singleton, partialProducts_correct,
    align, align, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have out : (Datapath.product53 a b an bn) = BitVec.ofNat 106 (Datapath.significand53 a an * Datapath.significand53 b bn) := by
    rw [← Datapath.product53_correct]
    simp
  rw [out]
  apply congrArg (BitVec.ofNat 106)
  unfold hiddenB
  rw [BitVec.toNat_cons', Nat.shiftLeft_eq]
  cases an <;> cases bn <;> simp [hiddenA, Datapath.significand53, Datapath.restoreSignificand] <;> grind only

/-- **Source:** Russinoff §16.2, Lemma 16.1.
**Statement:** Reading the final 106 bits as an unsigned integer gives the full product of the two restored significands.
**Proof:** Transfer the arithmetic specification of the 53-bit multiplier through the verified compressor-tree equality.
**Formalization:** The equality is in the natural numbers and includes the high product bit. -/
theorem computeProduct_value (a b : BitVec 52) (an bn : Bool) :
    (computeProduct a b an bn).toNat = Datapath.significand53 a an * Datapath.significand53 b bn := by
  rw [computeProduct_correct, Datapath.product53_correct]

/-!
## From the tree to the unrounded product

Each unpacked operand carries the binary weight of its least significant
fraction bit. The product adds those weights, attaches the XOR of the two
signs, and keeps all 106 columns. For example, multiplying two minimum
positive subnormals gives coefficient one on the $2^{-2148}$ grid. The
subsequent shift and sticky bit belong to the handoff to the fused adder.
-/

/-- **Source:** Russinoff §16.2, Corollary 16.2, and §16.4.
**Definition:** Form the finite unrounded product directly from the companion circuit's compressor tree.
**Rationale:** The coefficient, low-bit weight and sign suffice for the fused adder's input conversion.
**Formalization:** Both inputs use the existing finite binary64 operand record. -/
def unroundedProduct (a b : Datapath.Finite64) : Datapath.Product64 :=
  ⟨a.sign ^^ b.sign, a.exponent + b.exponent, computeProduct a.fraction b.fraction a.leading b.leading⟩

/-- **Source:** Russinoff §16.2, Corollary 16.2.
**Statement:** The tree produces the same whole record as the width-generic product model.
**Proof:** Replace the concrete tree coefficient by its proven product-word equivalent.
**Formalization:** Record equality also preserves the sign of a zero result. -/
theorem unroundedProduct_eq (a b : Datapath.Finite64) :
    unroundedProduct a b = Datapath.unrounded64 a.fraction b.fraction a.leading b.leading
      a.sign b.sign a.exponent b.exponent := by
  simp only [unroundedProduct, Datapath.unrounded64, computeProduct_correct]

/-- **Source:** Russinoff §16.2, Corollary 16.2.
**Statement:** The unrounded output of the concrete multiplier represents the exact signed rational product.
**Proof:** Transfer the unrounded arithmetic theorem through equality of the product records.
**Formalization:** All fraction bits are preserved until the subsequent record conversion. -/
theorem unroundedProduct_correct (a b : Datapath.Finite64) :
    (unroundedProduct a b).value = a.value * b.value := by
  rw [unroundedProduct_eq, Datapath.unrounded64_correct]
  rfl

/-- **Source:** Russinoff §16.4, Lemma 16.8(c).
**Statement:** The sign output of a nonzero finite product is set exactly when the numerical product is negative.
**Proof:** The coefficient is unsigned and its binary scale is positive. Apply the selected sign to this positive magnitude.
**Formalization:** The nonzero hypothesis excludes the two signed zero encodings. -/
theorem unroundedProduct_negative (a b : Datapath.Finite64) (nz : a.value * b.value ≠ 0) :
    (unroundedProduct a b).negative = true ↔ a.value * b.value < 0 := by
  rw [← unroundedProduct_correct] at nz ⊢
  generalize unroundedProduct a b = p at *
  cases p with
  | mk sign exponent coefficient =>
    have mag : 0 ≤ (coefficient.toNat : Rat) * Float.binaryScale exponent :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Float.binaryScale_pos _))
    cases sign <;> simp [Datapath.Product64.value, Rat.neg_mul] at * <;> grind

-- The source's separate parity and carry words for one mixed input check
-- the wiring more closely than checking only the final addition.
example : compress (partialProduct 0x123456789abcd 0xfedcba9876543) (hiddenA 0xfedcba9876543 true) (hiddenB 0x123456789abcd true false) =
    (0x2eec1a57c1b2e436a710b181727, 0x2223ab52732a351b3254cd2c080) := by decide +kernel

end FormalArithmetic.Datapath.BoothTree64
