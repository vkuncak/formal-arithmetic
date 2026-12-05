import FormalArithmetic.Div.ReciprocalSeed
import FormalArithmetic.Float.PrecisionRounding

/-!
# Division with fused multiply-add

Near the end of a division, the estimated product $bq$ may agree with
the dividend $a$ in nearly every bit. Their tiny difference carries
the information needed to improve $q$. A fused multiply-add forms
$xy+z$ exactly and rounds once. Applied to $(-b)q+a$, it preserves
the low product bits through the subtraction. Multiplying the resulting
residual by an approximate reciprocal supplies the quotient correction.

For example, at four significant bits, $x=y=9/8$ and $z=-5/4$ give
an exact fused result of $1/64$. Rounding the product to $5/4$ first
would lose that residual.

The two division schedules begin with the same table polynomial.
The single-precision schedule uses a normalized 24-bit denominator
directly. The double-precision schedule first truncates the denominator
to 24 significant bits for the table, then performs every refinement
against the original 53-bit denominator.

Both schedules round intermediate operations to nearest-even. The
final quotient correction uses the requested mode.

## Follow the two corrections

The reciprocal error is $e=1-by$ for denominator $b$ and approximate
reciprocal $y$. In exact arithmetic the update $y+ey$ changes that
error to $e^2$. The refinement proofs account for each rounding in
the actual update. The quotient uses a related residual $r=a-bq$.
Adding $ry$ to $q$ uses the improved reciprocal to correct the
quotient by approximately $r/b$.

The final step starts from a *faithful* quotient, meaning that it
lies within one last-bit spacing of the exact quotient. The
correction theorem shows that the final arithmetic expression lies
on the same side of the relevant rounding thresholds as $a/b$.
The proof treats exact results and binade boundaries explicitly.
The finite checks near 2 supply the last reciprocal error bound at
the denominators where the general estimate is too coarse.

For $a=3/2$ and $b=5/4$, the exact quotient is $6/5$. It lies
between two consecutive 24-bit values. Toward zero gives
$10066329/8388608$, while nearest-even gives $10066330/8388608$.

```lean
import FormalArithmetic.Div.FMA

open FormalArithmetic.Div
#eval divsp (3/2) (5/4) .towardZero
#eval divsp (3/2) (5/4) .nearestEven
#eval divdp (3/2) (5/4) .nearestEven
```

## Follow the wires through one example

Take the single-precision calculation for $a=3/2$ and $b=5/4$ again.
The table produces $y_0=13421773/16777216$. Multiplying by $a$ and
rounding gives $q_0=5033165/4194304$, slightly above $6/5$. The
first residual is $-1/16777216$. It has a sign because the preliminary
quotient is too high, and its scale is many orders smaller than $a$.
Computing $a-bq_0$ with one fused operation preserves this difference.

In this example, the intermediate rounded updates leave the reciprocal
and preliminary quotient at their original values. The final residual
still tells the last FMA which side of the quotient candidate to use.
Nearest-even returns that candidate. Toward zero returns the adjacent
value below it. This is why the final operation takes the caller's
rounding mode even when the previous operation already produced a number
at the target precision.

The schedules are Russinoff §11.4, Definitions 11.2 and 11.3. The
executable entry points are `divsp` and `divdp`. For the reciprocal
side of the data flow see `refineReciprocal24` and
`refineReciprocal53`. The residual and its update both use
`fusedMulAdd`. The end-to-end statements are `divsp_correct` and
`divdp_correct`.

Wikipedia’s account of multiply–accumulate distinguishes a fused
operation from a product and sum with an intervening rounding.
[Multiply–accumulate operation](https://en.wikipedia.org/wiki/Multiply%E2%80%93accumulate_operation)
-/

namespace FormalArithmetic.Div

open FormalArithmetic.Float

/-- **Source:** Russinoff, Chapter 11, introduction and §11.2.
**Definition:** Compute the product and sum exactly and round once.
**Rationale:** The residual can retain meaningful bits that rounding the
product independently would discard.
**Formalization:** Exact rational arithmetic models the intermediate value.
The result uses the chapter's precision rounding with unbounded exponent. -/
def fusedMulAdd (mode : RoundingMode) (precision : Int) (x y z : Rat) : Rat :=
  (roundPrecision mode precision (x * y + z)).value

/-- **Source:** Russinoff, Chapter 11, introduction, single-rounding rule.
**Statement:** A representable exact multiply-add result survives rounding.
**Proof:** The precision rounding theorem fixes an input on its own grid.
**Formalization:** The hypothesis refers to the grid weight selected for the
exact product plus addend. -/
theorem fusedMulAdd_onGrid (mode : RoundingMode) (precision : Int) (x y z : Rat) (index : Int)
    (h : x * y + z = (index : Rat) * binaryScale (binaryExponent (x * y + z) + 1 - precision)) :
    fusedMulAdd mode precision x y z = x * y + z := by
  unfold fusedMulAdd
  exact congrArg Rounded.value (roundPrecision_onGrid mode precision (x * y + z) index h)

/-- **Source:** Russinoff, Chapter 11, §11.1, Definition 11.1.
**Definition:** Round the exact table-based reciprocal polynomial to 24 significant bits.
**Rationale:** Nearest-even rounding supplies the seed expected by the later stages.
**Formalization:** The exact polynomial is evaluated before rounding. -/
def rcp24 (b : Rat) : Rat :=
  (roundPrecision .nearestEven 24 (reciprocalSeedExact b)).value

/-- **Source:** Russinoff, Chapter 11, §11.4, Definition 11.2.
**Definition:** Produce the single-precision reciprocal correction from its seed.
**Rationale:** The residual estimates the error in the product of the
denominator and seed. The update scales the estimate by the seed.
**Formalization:** Both operations use 24 significant bits and nearest-even. -/
def refineReciprocal24 (b y0 : Rat) : Rat :=
  let e0 := fusedMulAdd .nearestEven 24 (-b) y0 1
  fusedMulAdd .nearestEven 24 e0 y0 y0

/-- **Source:** Russinoff, Chapter 11, §11.4, Definition 11.3.
**Definition:** Produce the first and last double-precision reciprocal refinements.
**Rationale:** The last update uses a second residual and a more accurate
reciprocal to scale it.
**Formalization:** Return `y1` and `y3`, the reciprocal values consumed by the
first and last quotient corrections. -/
def refineReciprocal53 (b y0 : Rat) : Rat × Rat :=
  let e0 := fusedMulAdd .nearestEven 53 (-b) y0 1
  let y1 := fusedMulAdd .nearestEven 53 e0 y0 y0
  let e1 := fusedMulAdd .nearestEven 53 (-b) y1 1
  let y2 := fusedMulAdd .nearestEven 53 e0 y1 y0
  let y3 := fusedMulAdd .nearestEven 53 e1 y2 y1
  (y1, y3)

/-- **Source:** Russinoff, Chapter 11, §11.4, Definition 11.2.
**Definition:** Run the single-precision division schedule.
**Rationale:** Two residual corrections turn the initial quotient into the
final rounded result.
**Formalization:** Intermediates use nearest-even at precision 24. The
caller supplies the rounding mode for the final FMA. -/
def divsp (a b : Rat) (mode : RoundingMode) : Rat :=
  let y0 := rcp24 b
  let q0 := (roundPrecision .nearestEven 24 (a * y0)).value
  let y1 := refineReciprocal24 b y0
  let r0 := fusedMulAdd .nearestEven 24 (-b) q0 a
  let q1 := fusedMulAdd .nearestEven 24 r0 y1 q0
  let r1 := fusedMulAdd .nearestEven 24 (-b) q1 a
  fusedMulAdd mode 24 r1 y1 q1

/-- **Source:** Russinoff, Chapter 11, §11.4, Definition 11.3.
**Definition:** Run the double-precision division schedule.
**Rationale:** The initial lookup uses the truncated denominator. The
subsequent refinements recover the precision needed by the final correction.
**Formalization:** All intermediate multiply-adds use the full denominator
where applicable and round to nearest-even at precision 53. -/
def divdp (a b : Rat) (mode : RoundingMode) : Rat :=
  let y0 := rcp24 (roundPrecision .towardZero 24 b).value
  let q0 := (roundPrecision .nearestEven 53 (a * y0)).value
  let (y1, y3) := refineReciprocal53 b y0
  let r0 := fusedMulAdd .nearestEven 53 (-b) q0 a
  let q1 := fusedMulAdd .nearestEven 53 r0 y1 q0
  let r1 := fusedMulAdd .nearestEven 53 (-b) q1 a
  fusedMulAdd mode 53 r1 y3 q1

/-!
## Finite checks near 2

In the error analysis, the final reciprocal approximation has to be
particularly accurate when the denominator is close to 2. The single
schedule uses its first corrected reciprocal in the final FMA.
Lemma 11.7 introduces that value as $y_1$ but then prints $y_3$.
The finite test below uses $y_1$, the value in the schedule.
-/

private def lastDenominator (bits k : Nat) : Rat :=
  2 - ((k + 1 : Nat) : Rat) / (2 : Rat) ^ bits

private def good24 (k : Nat) : Bool :=
  let b := lastDenominator 23 k
  decide ((1 - b * refineReciprocal24 b (rcp24 b)).abs < (1 : Rat) / 2^24)

private def good53 (k : Nat) : Bool :=
  let b := lastDenominator 52 k
  let y0 := rcp24 (roundPrecision .towardZero 24 b).value
  decide ((1 - b * (refineReciprocal53 b y0).2).abs < (1 : Rat) / 2^53)

private theorem good24_all : (List.range 7).all good24 = true := by
  decide +kernel

-- Independent closed blocks keep kernel reduction from retaining a whole
-- 1027-case traversal in one proof. The last block covers three inputs.
private def good53Block (block : Nat) : Bool :=
  (List.range' (32 * block) (min 32 (1027 - 32 * block))).all good53

private theorem good53_block00 : good53Block 0 = true := by decide +kernel
private theorem good53_block01 : good53Block 1 = true := by decide +kernel
private theorem good53_block02 : good53Block 2 = true := by decide +kernel
private theorem good53_block03 : good53Block 3 = true := by decide +kernel
private theorem good53_block04 : good53Block 4 = true := by decide +kernel
private theorem good53_block05 : good53Block 5 = true := by decide +kernel
private theorem good53_block06 : good53Block 6 = true := by decide +kernel
private theorem good53_block07 : good53Block 7 = true := by decide +kernel
private theorem good53_block08 : good53Block 8 = true := by decide +kernel
private theorem good53_block09 : good53Block 9 = true := by decide +kernel
private theorem good53_block10 : good53Block 10 = true := by decide +kernel
private theorem good53_block11 : good53Block 11 = true := by decide +kernel
private theorem good53_block12 : good53Block 12 = true := by decide +kernel
private theorem good53_block13 : good53Block 13 = true := by decide +kernel
private theorem good53_block14 : good53Block 14 = true := by decide +kernel
private theorem good53_block15 : good53Block 15 = true := by decide +kernel
private theorem good53_block16 : good53Block 16 = true := by decide +kernel
private theorem good53_block17 : good53Block 17 = true := by decide +kernel
private theorem good53_block18 : good53Block 18 = true := by decide +kernel
private theorem good53_block19 : good53Block 19 = true := by decide +kernel
private theorem good53_block20 : good53Block 20 = true := by decide +kernel
private theorem good53_block21 : good53Block 21 = true := by decide +kernel
private theorem good53_block22 : good53Block 22 = true := by decide +kernel
private theorem good53_block23 : good53Block 23 = true := by decide +kernel
private theorem good53_block24 : good53Block 24 = true := by decide +kernel
private theorem good53_block25 : good53Block 25 = true := by decide +kernel
private theorem good53_block26 : good53Block 26 = true := by decide +kernel
private theorem good53_block27 : good53Block 27 = true := by decide +kernel
private theorem good53_block28 : good53Block 28 = true := by decide +kernel
private theorem good53_block29 : good53Block 29 = true := by decide +kernel
private theorem good53_block30 : good53Block 30 = true := by decide +kernel
private theorem good53_block31 : good53Block 31 = true := by decide +kernel
private theorem good53_block32 : good53Block 32 = true := by decide +kernel

private theorem good53_blocks (block : Nat) (h : block < 33) : good53Block block = true :=
  match block with
  | 0 => good53_block00
  | 1 => good53_block01
  | 2 => good53_block02
  | 3 => good53_block03
  | 4 => good53_block04
  | 5 => good53_block05
  | 6 => good53_block06
  | 7 => good53_block07
  | 8 => good53_block08
  | 9 => good53_block09
  | 10 => good53_block10
  | 11 => good53_block11
  | 12 => good53_block12
  | 13 => good53_block13
  | 14 => good53_block14
  | 15 => good53_block15
  | 16 => good53_block16
  | 17 => good53_block17
  | 18 => good53_block18
  | 19 => good53_block19
  | 20 => good53_block20
  | 21 => good53_block21
  | 22 => good53_block22
  | 23 => good53_block23
  | 24 => good53_block24
  | 25 => good53_block25
  | 26 => good53_block26
  | 27 => good53_block27
  | 28 => good53_block28
  | 29 => good53_block29
  | 30 => good53_block30
  | 31 => good53_block31
  | 32 => good53_block32
  | n + 33 => by omega

private theorem good53_checked (k : Nat) (hk : k < 1027) : good53 k = true := by
  let block := k / 32
  have hblock : block < 33 := by dsimp [block]; omega
  have hmem : k ∈ List.range' (32 * block) (min 32 (1027 - 32 * block)) := by
    rw [List.mem_range']
    refine ⟨k % 32, ?_, ?_⟩ <;> dsimp [block] <;> omega
  have h := List.all_eq_true.mp (good53_blocks block hblock) k hmem
  exact h

/-- **Source:** Russinoff, Chapter 11, §11.4, Lemma 11.7, with the reciprocal
specified by Definition 11.2.
**Statement:** At the seven consecutive 24-bit denominators below 2, the
single-precision refined reciprocal has relative error less than two to
the power minus 24.
**Proof:** Reduce the exact rational check at each of the seven inputs.
**Formalization:** The input number `k` is zero-based, so the denominator
uses the offset `k+1`. -/
theorem refineReciprocal24_nearTwo (k : Nat) (hk : k < 7) :
    let b := 2 - ((k + 1 : Nat) : Rat) / (2 : Rat) ^ (23 : Nat)
    (1 - b * refineReciprocal24 b (rcp24 b)).abs < (1 : Rat) / 2^24 := by
  have h := List.all_eq_true.mp good24_all k (List.mem_range.mpr hk)
  exact of_decide_eq_true h

/-- **Source:** Russinoff, Chapter 11, §11.4, Lemma 11.9.
**Statement:** At the 1,027 consecutive 53-bit denominators below 2, the
double-precision final reciprocal has relative error less than two to
the power minus 53.
**Proof:** Reduce the exact rational check at all values in the finite range.
**Formalization:** The input number `k` is zero-based. The check uses the
second result of `refineReciprocal53`, representing the schedule's `y3`. -/
theorem refineReciprocal53_nearTwo (k : Nat) (hk : k < 1027) :
    let b := 2 - ((k + 1 : Nat) : Rat) / (2 : Rat) ^ (52 : Nat)
    let y0 := rcp24 (roundPrecision .towardZero 24 b).value
    (1 - b * (refineReciprocal53 b y0).2).abs < (1 : Rat) / 2^53 := by
  exact of_decide_eq_true (good53_checked k hk)

end FormalArithmetic.Div
