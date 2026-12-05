# Lean proof notes

These notes record representation choices, counterexamples, and proof techniques on the project's pinned Lean toolchain. Add an observation when a Lean experiment changes how you would approach a similar proof. Name the relevant lemma or tactic and give enough detail to reproduce the result.

| Area | Notes |
| --- | --- |
| Building blocks | [Toolchain and audit](#toolchain-and-audit) · [Word arithmetic](#word-arithmetic) · [Floating-point values and rounding](#floating-point-values-and-rounding) |
| Arithmetic circuits | [Adders](#adders-and-gate-networks) · [Multipliers](#multiplication-and-booth-recoding) · [SRT selectors and roots](#srt-division-and-square-root) · [Division using FMA](#division-using-fused-multiply-add) |
| Circuit interfaces | [Instruction results and word invariants](#architectural-interfaces-and-word-invariants) · [Typed ports and clocks](#typed-ports-and-clocks) |
| Datapaths | [Binary64 multiplication](#binary64-multiplication-and-scaling) · [Binary64 addition](#binary64-addition-and-fma) · [Radix-8 division](#radix-8-division) · [Radix-2 division](#radix-2-word-division) · [Graphics FMA](#graphics-fma) |
| Detailed derivations | [Binary64 adder register proof](add-schedule17-lean-notes.md) · [Radix-4 square-root word proof](square-root-lean-notes.md) |

## Toolchain and audit

- **Toolchain.** Lean 4.36.0 at commit `611c117b` supplies `BitVec`, its `Nat` interpretation, and `omega`. The dependency-free Lake package has a library and a test root. `lake build` checks both, and the verifier runs the declaration audit explicitly because the report is a generated file.
- **Inspect compiled declarations before filtering names.** `Environment.getModuleIdxFor?` identifies the module a constant came from. In an isolated test, `native_decide` inside a private regression theorem introduced an axiom with a generated name. The audit checks project axioms before collecting the public declarations for the reader, so such a proof fails verification. Use `bash scripts/verify.sh` to create the report directory and regenerate the audit on warm Lake builds.
- **Exact arithmetic.** The pinned `Init.Data.Rat` has a normalized numerator and positive denominator, integer powers, floor, ceiling, and order lemmas. The floating-point reference uses these operations directly. Give quotient specifications an explicit nonzero divisor hypothesis because division is total in Lean. [Lean rational arithmetic](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Rat/Lemmas.lean)
- **SAT proof dependencies.** In Lean 4.36.0, the SAT-backed paths of `bv_decide` and `bv_check` call native evaluation for the LRAT certificate. An on-disk certificate takes the same path. Preprocessing may solve a goal before it reaches SAT. Check the compiled declaration’s transitive axioms to distinguish the cases. Small Boolean goals can use `cases` or kernel reduction with `decide`. [Lean bit-vector prover](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean)

## Word arithmetic

- **Signed slices.** Lean 4.36 only needs `Int.shiftRight_eq_div_pow` and
  `BitVec.toNat_ofInt` for the quotient/remainder view. For the book's
  reduce-then-divide view, expand `Int.emod_def`, use `Int.sub_mul_ediv_left`
  to divide away the first power-of-two factor, then combine the divisions
  with `Int.ediv_ediv_of_nonneg`. This handles negative inputs and zero
  lengths without case splits. The word extraction interface uses
  `extractLsb' start len`, which represents an empty slice directly.
- **Range side conditions.** The Mathlib `positivity` tactic is unavailable
  in the lean-only imports. Use `Int.pow_ne_zero`, `Int.pow_nonneg`, and
  `Rat.zpow_pos` with decidable base cases. The `Int.ofNat` constructor
  sometimes needs rewriting to a natural coercion with
  `Int.ofNat_eq_natCast` before `omega` sees the expected expressions.
- **Fixed point.** The toolchain defines both natural and integer powers
  on `Rat`. Explicitly type the width as `Int` in the place-weight exponent
  so point positions outside the word keep their signed offsets. The
  reverse encoding proof cancels a nonzero scale with
  `Rat.mul_div_cancel` and computes the grid coordinate using
  `Rat.floor_intCast`. For unsigned words, `BitVec.ofNat_toNat` reduces
  to `setWidth`, which then simplifies using `BitVec.setWidth_eq`.
- **Unbounded Boolean operations.** Lean 4.36 supplies signed shifts
  and natural-number Boolean operations. Pattern-match integers as
  `Int.ofNat n` or `Int.negSucc n`; low-word encoding of the latter is
  complement of the encoding of `n`. The `BitVec.ofNat_and`,
  `BitVec.ofNat_or`, and `BitVec.ofNat_xor` rules commute with encoding.
  After extensionality, `grind` handles the remaining Boolean goals.
- **Complement and zero padding.** `BitVec.extractLsb'_not_of_lt`
  requires a strict upper bound. At the exact upper edge, prove the
  weaker `start + len ≤ w` contract directly. An extracted valid bit
  `i < len` satisfies `start + i < w`; this is the side condition used
  by `BitVec.getLsbD_not`. With an out-of-range slice, complement after
  zero padding would turn the padding bits on.
- **Kernel reduction of rational examples.** Plain `decide` can get stuck at the numerator of a closed `Rat` product. `decide +kernel` checks these concrete equalities and passes the axiom audit. General fixed-point theorems still use the algebraic laws.

## Floating-point values and rounding

Many rounding proofs begin by finding the integer grid on which the neighboring representable values lie.

Lean 4.36 provides a fast signed-shift implementation of rational grid truncation in
`Rat.toDyadic`. Its semantics and enclosure lemmas in `Init.Data.Dyadic.Basic`
already cover negative inputs and negative fractional bit counts. For example, truncating
$-5/3$ at $-2$ fractional bits gives $-4$. The greatest-point proof uses
`Rat.le_floor_iff` after multiplying by the positive scale.

For a nonzero rational magnitude $m$, shifting by the bit length of its denominator gives
a rational at least one. The binary logarithm of its integer part, minus the shift,
then locates the original exponent with one integer logarithm. Comparing exponents
using their interval bounds avoids unfolding those computations in the neighbor proofs.
Representing exact values as integer multiples of a binary scale makes adjacency reduce
to an integer gap of at least one. The predecessor of an exact power of two uses the
preceding exponent interval. At precision one this gives neighbors $1/2$ and $2$ around $1$.

### Format fields

- Match the sign bit with `BitVec.cons` and do all field extraction on the remaining word. Reassembling the exponent and significand then uses `BitVec.extractLsb'_append_extractLsb'`. The width alias can obscure this rewrite under tactic transparency. Expose its definition with `change` before rewriting.
- At exponent field zero, an explicit integer bit distinguishes the pseudo-denormal alias. When that bit is one, `BitVec.setWidth_succ` equates the stored significand to the fraction plus the leading weight. The corresponding normal uses exponent field one. This is enough to show exact decoding and sign are preserved by canonicalization.
- The exact rational encoder calculates a candidate from the normalized exponent or the denormal grid and checks its decoded value. Soundness follows from checking the decoded rational. For completeness, recover the exact exponent from the normal interval, or use the fixed denormal scale. Cancelling the scale under the floor recovers the original integer significand. Canonicalizing the result leaves its value and sign intact.
- **Derived instances in the audit.** The elaborator can assign a source range to a generated instance method such as `instReprRoundingMode.repr`. Audit its axioms before excluding an undocumented instance artifact from the reader inventory. The source audit still requires a match for every written instance.

### Rounding decisions and tininess

- The exact reference rounds the unsigned magnitude on a positive rational
  grid, then restores the sign. One Boolean rule handles all seven modes.
  Carry is represented by the widened grid index, which allows the upper
  neighbor to cross into the next binade.
- In Lean 4.36.0, kernel `decide` can get stuck evaluating a closed
  inequality involving rational division, even `0 < (1 / 2 : Rat)`.
  Rewrite `Rat.div_def` and use `Rat.mul_pos` and `Rat.inv_pos`. Use
  `#guard` for executable regressions and algebraic proofs for contracts.
- `Rat.floor_le`, `Rat.lt_floor_add_one`, and `Rat.le_floor_iff` bridge
  integer and rational calculations. To identify the floor of a natural
  quotient, use `Nat.div_mul_le_self` and `Nat.div_lt_iff_lt_mul` after
  multiplying by the positive divisor. An explicit
  `((m / d : Nat) : Rat)` preserves integer division where coercion
  inference might choose a different domain. Expand `Rat.sub_eq_add_neg`
  before distributing multiplication over subtraction.
- `Nat.mod_mul` gives the discarded remainder in two pieces and
  `Nat.testBit_eq_decide_div_mod_eq` supplies the guard bit. Use
  `simp only` while matching a cast of a natural product with
  `frac_half_le` or `frac_half_eq`. Unrestricted simplification can
  distribute that cast and hide the lemma's left-hand side. To rewrite
  an equivalence under `decide (x ≠ y)`, expose the equality using
  `ne_eq`. Parenthesize a Boolean disjunction before comparing it for
  equality. Otherwise precedence and Boolean coercions can produce a
  different proposition that still elaborates.
- `roundFixed_eq_grid` treats a negative sign as a nonzero magnitude so
  it agrees with the rational sign test. The algorithm is total and also
  produces zero and an exact flag for a zero magnitude with either sign.
  Chapter 5's encoding type is where signed zero belongs.
- `roundDenormal_eq_precision` requires only the exponent identity. It
  covers negative effective precision without a separate rounding
  implementation. In `underflows`, the inexact flag comes from the
  denormal grid in both timing modes. The after-rounding test compares
  the unrestricted precision result to the smallest normal. The fixed thresholds and the injected-integer comparisons implement the shortcuts of Lemmas 6.108 and 6.110.
- `roundFixed_odd_intermediate` proves the fixed-point version of the
  two-extra-bit result. The intermediate round-to-odd operation is
  equivalent to OR-ing the retained index with the one-bit inexact
  flag. `Nat.shiftRight_or_distrib`, `Nat.or_mod_two_pow`,
  and `Nat.testBit_or` then show that it changes only the final
  sticky contribution. Extending the result to arbitrary rational
  inputs requires a proof that the fine and coarse grids align and
  that the intermediate rounding preserves the relevant binade.
- `roundFixedInjected_eq_roundFixed` verifies the constant-injection
  algorithm and the inexact flag obtained from the injected residue.
  For nearest-even the retained parity selects either $h$ or $h-1$,
  where $2h$ is the grid step. This equivalent midpoint adjustment
  presupposes the original retained parity. For verification,
  `Nat.mul_add_div` keeps the retained quotient and bounds the
  rounding carry by one. Convert obligations such as
  `decide (d ≤ remainder + bias) = true` with `decide_eq_true`
  before calling `omega`.
- `TininessThreshold.lean` proves the sharp even-boundary comparison once.
  Reuse it for the denormal step $2^{E+1-p}$ and the preceding-binade
  precision step $2^{E-p}$. The below-half case follows from the upper bound
  on the rounded grid index. Casting a Nat power into Int and then Rat
  can print ambiguously. Use `change` to expose the intended coercions
  before rewriting.
- `InjectedTininess.lean` computes both flags directly from $M+C$,
  comparing with the translated boundary $B+C$. The displacement is
  half a denormal step for outward rounding and a quarter step for
  nearest. The integer tests use the book's parity-independent bias.
  The exact-scale specialization discharges the representation conditions
  without calculating a binary exponent.

- `roundGrid_odd_intermediate` handles arbitrary rationals if the coarse
  spacing is a positive multiple of four fine steps. Its proof keeps the
  strict comparison and equality to every even fine-grid point, including
  each coarse midpoint. This enables binade preservation and the
  significand-precision version without approximating non-dyadic inputs.
- `roundFromInjected_correct` uses the same parity-independent bias as
  `tinyFromInjected`. At a nearest-even midpoint the injected residue is
  zero, so clear the quotient's low bit. The widening preserves any final
  carry. `Nat.add_mod` can loop as a simp rule because its result has
  another addition under a remainder. Rewrite its intended occurrence
  once instead.

### Odd rounding at significant precision

- Odd intermediate rounding preserves the input binade at every precision $k\ge2$. Its lower and upper endpoints are fine-grid multiples $2^{k-1}$ and $2^k$, both even. Use `roundGrid_odd_preserves_even` at precisely these two indices; the resulting strict and non-strict bounds give `exponent_of_interval`. Taking the binary exponent of the absolute value handles negative operands with the same proof. Treat zero once with `roundGrid_onGrid`.
- The exponent equality keeps the final precision step identical in both calls. Its ratio to the fine step is $4\cdot2^{k-p-2}$ when $k\ge p+2$. Rewriting with `binaryScale_add` and `Rat.zpow_natCast` then applies the fixed-grid theorem to the exact, possibly non-dyadic input. The equality is between `Rounded` structures and checks the inexact flags as well as the values. At $p=2$, direct nearest-even rounding of $4/3$ gives $3/2$, whereas going through three-bit odd gives $5/4$ and then $1$. This executable counterexample catches an accidental weakening to one extra bit.

### Trial squaring and rounded square-root bounds

- Use natural numerator and positive denominator as the trial circuit inputs. After $n$ trials its numerator $t$ satisfies $t^2 b\le a4^n < (t+1)^2 b$. Multiplying the old inequalities by four leaves just one new odd trial to compare. The odd-root circuit sets its extra low bit exactly on a strict square inequality. `Nat.compare` packages the less-than, equality, and greater-than cases in one coarse-grid theorem.
- Normalize positive rational inputs using signed Euclidean division in `rootShift`. Exact powers of two preserve precision even for negative exponent shifts. On Lean 4.36.0 the ordered rational comparisons are available directly, but these imports do not supply an `Ord Rat` instance. `compareOfLessAndEq` gives the intended exact scalar comparison without introducing an orphan instance. `grind only` normalizes products of rational factors after the scaling and casting identities have been rewritten.
- For Lemma 7.18, derive the coarse-grid square comparison by multiplying by a positive shared denominator, then invoking the integer `oddRoot_compare`. Use the candidate's own precision-exactness witness from Chapter 4 when it shares the root binade; below or above that interval its order is determined by the two endpoint squares. The result covers arbitrary positive rationals, including non-dyadic radicands and candidates outside the root binade.
- For Lemma 7.17, positive fixed-grid rounding depends only on the comparisons to grid points and midpoints. If all comparisons to the half-grid transfer in one direction, the floor index cannot decrease; for equal indices `roundIncrement_exact` transfers each rounding decision. The two bits of extra precision make every such midpoint a coarse-grid candidate of `rootApprox_compare_grid`. The explicit binade and sign cases allow arbitrary rational lower and upper endpoints, including a negative lower endpoint. Every principal theorem is width- and precision-parametric.
- The regression suite checks 468 small numerator/denominator/precision triples, including zero precision and non-dyadics, against square brackets and every coarse-grid comparison. A three-bit nearest-even test straddles $81/64$, whose exact root is the midpoint $9/8$. A rational on either side rounds in opposite directions; the midpoint rounds downward for nearest-even and upward for nearest-away. Closed checks at internal precisions 25 and 54 exercise exact squares. `#print axioms` for both main Chapter 7 theorems reports only the three allowed logical axioms.

## Adders and gate networks

The ripple proof is an induction over the low prefix of each operand. The induction exposes one bit and gives it the correct power-of-two weight.

- **Expose the next bit of a prefix.** `BitVec.setWidth_succ` expresses the low `n + 1` bits as `BitVec.cons (x.getLsbD n) (x.setWidth n)`. Apply `congrArg BitVec.toNat` and simplify with `BitVec.toNat_cons'` to expose the sum of the low prefix and the weighted bit. The unprimed lemma uses bitwise OR. At the full width, `BitVec.setWidth_eq` removes the resize.
- **Prepare symbolic products for `omega`.** Scale `fullAdder_correct` by `2 ^ n` using `congrArg`. Distribute the product and align the factors using `Nat.mul_add`, `Nat.mul_assoc`, and `Nat.mul_comm`. Once identical weighted terms appear on the two sides of the invariant, `omega` can finish by combining linear equalities.
- **Handle the empty prefix directly.** `BitVec.toNat_zero_length` simplifies the base case. The empty addition passes its carry through, which makes the widened equation hold at width zero. `getLsbD` returns false past the input width, so the private prefix theorem can quantify over all prefix lengths without an index side condition.
- **Check execution separately from the generic theorem.** Boolean case splitting and `decide` prove the full-adder identity. The ripple theorem uses only `propext` and `Quot.sound` in its transitive axiom closure. The regression suite uses `#guard` for executable comparisons against quotient and remainder. A local `#eval` also propagated a carry through a 1024-bit all-ones word. The implementation allocates a new prefix per step, so measure allocation before adopting it as the fast path for very wide words.

### Carry-save compression

- **Reuse the column identity with word operations.** `BitVec.cons_xor_cons`, `BitVec.cons_and_cons`, and `BitVec.cons_or_cons` move a shared Boolean operation across a head bit and the low word. After splitting the three inputs with `BitVec.setWidth_succ`, use these rewrites and `BitVec.toNat_cons'` to recover the same three-bit expression as `fullAdder_correct`. The executable compressor calls word operations directly. The induction consumes one column at a time.
- **Keep the carry word unshifted.** Give it weight two in the `Nat` theorem. For a datapath that wants to shift the raw carry, widen it first. The worked four-bit example represents 28 as `2 + 2 * 13`. Shifting 13 at width four yields 10 and discards the top contribution.
- **Match the simplifier’s product orientation.** With `Nat.shiftLeft_eq`, the compressor’s new high-bit weight appears on the right of the bit value. Multiply the full-adder identity on the right by `2 ^ w` before distributing with `Nat.add_mul`. The audit again reports `propext` and `Quot.sound`. The small-width tests check each output column as well as the total, since distinct pairs can have the same weighted sum.

### Carry lookahead and prefix addition

- Represent an interval of columns by its lower endpoint and length. The spec `carryBlock bits lo len` folds `carryCompose` over that interval. The empty block has generate false and propagate true. This convention gives `carryBlock_append` without a nonemptiness hypothesis and makes each topology a separate interval proof. For arithmetic arguments, derive the equivalent endpoint version using `lo + (mid - lo) = mid` and `mid - lo + (hi - mid) = hi - lo`. State the endpoint ordering before passing the arithmetic to `omega`.
- Boolean identities close with `simp [Bool.and_or_distrib_left, Bool.and_assoc, Bool.or_assoc]`. The Boolean carry from `carryBit` agrees with the full-adder carry by the eight cases. In the shared unsigned sum theorem, scale the existing one-column equation by the column weight and feed the resulting linear combinations to `omega`. This lets `addFromPrefixes_correct` establish each complete adder once its prefix evaluator is proved.
- For Ladner–Fischer's alignment, use `Nat.mod_mod_of_dvd` to recover the remainder modulo half a block from the full-block remainder. In the upper half, `Nat.mod_eq_sub_mod` removes one half and `Nat.mod_eq_of_lt` removes the second remainder. Use `Nat.dvd_sub_mod` on the aligned base to evaluate the lower-half endpoint modulo the half-block size.
- Brent–Kung and Han–Carlson need a bounded version of the number of trailing zeros of the positive column endpoint. Compute its span by searching only the network depths for the largest power of two dividing `i + 1`. For the reduction proof, use `Nat.pow_dvd_pow`, `Nat.dvd_sub`, and `Nat.le_of_dvd` to show that the earlier child is aligned and subtraction stays in range. After reduction, each distribution step strictly decreases the high column because the span is positive. The direct recursive implementation follows the book's node dependencies. A stage table would save repeated work when evaluating shared children in software.
- Lean 4.36 warns on `if_pos` and `if_neg`. Use `ite_eq_left` and `ite_eq_right`. In symbolic power-of-two window proofs, `change` often exposes a definitional equality such as `2 ^ (k + (d + 1)) = 2 ^ (k + d) * 2` in a form easier to match than `rw`. The explicit `rfl` after simplification in the block-joining induction handles definitionally equal forms that simplification prints as `m + n` and `m.add n`.
- `#print axioms` on all five exact adder theorems reports `propext` and `Quot.sound`. The regression module compares quotient and remainder with natural-number addition exhaustively for lookahead widths 0–4 and all four network topologies at widths 1, 2, and 4. It also checks representative 8-, 16-, 32-, and 64-bit inputs, including every admissible Han–Carlson parameter for those cases.

### Zero anticipation and counting

- The CLZ tree returns a Boolean zero detector and a `BitVec d` count at depth $d$. Construct the parent count with `BitVec.cons`; its high bit is the upper child's zero flag. The count for an all-zero segment does not fit its width. The nonzero contract `count + value.log2 + 1 = width` avoids truncated subtraction. Use `Nat.log2_eq_iff` and `Nat.div_lt_iff_lt_mul` to move bounds through a split or right padding.
- The carry-in trailing-zero predictor follows from one use of `compress3_correct` on `x`, `y`, and their XOR. The parity word is zero and the majority word is OR. After the identity is projected to the low slice, `BitVec.xor_eq_zero_iff` and `BitVec.self_eq_add_left` give the zero-prefix criterion at any width.
- For known order, write $A$ for the complement of propagate and $K$ for kill. The low result including carry one is $D=A-2K$. The predictor is $A$ XOR $2K$. Its highest one marks the highest mismatching column $j$. Prove that $A$'s bit there is one by dividing both operands by $2^j$. The quotients differ by one and their halves agree. Inclusion of each kill bit in $A$ bounds cancellation: if $j>0$ then $2^{j-1}<D<2^{j+1}$. This simultaneously bounds the exponents of $D$ and $D-1$.
- For unknown order, rewrite the triple-column circuit using the two ordered marker words $U,V$ for the inputs and their complements. Its bit $j$ is $(U_j\lor U_{j+1})\land(V_j\lor V_{j+1})$. The identity $U$ XOR $V=2A$ shows $V_{j+1}=1$ at $U$'s highest mismatch whenever this bit lies below the top column. Thus the symmetrized predictor retains the same leading index. Complementing both operands exchanges generate and kill and covers the other order. This proof uses the printed circuit as defined and checks all three exceptional sums.
- Concrete checks cover every input word through eight bits for the tree, every pair of operands through five bits for the anticipators and both carry inputs and every low slice for the trailing-zero test. The 32- and 64-bit examples run through the same definitions. Both general LZA contracts use only `propext`, `Classical.choice`, and `Quot.sound`.

### Gate evaluation and sharing

- A circuit expression separates wiring from input values. `Gate.eval` assigns Boolean values, and the width-indexed circuit records the actual output positions. The proofs compare evaluations at symbolic width against the corresponding arithmetic functions. The two output buses of a carry-save compressor compare through `BitVec.eq_of_getLsbD_eq_iff` and the library's per-bit rules for vector AND, OR, and XOR.
- Use the factored full-adder carry from Figure 8.3, `g || (p && cin)`, with `g = a && b` and `p = a XOR b`. The eight input assignments show that it agrees with the majority form. The factored carry has one occurrence of the incoming carry wire, which avoids duplicating a whole ripple chain inside another carry wire. The expression interpreter still evaluates shared subexpressions each time they are reached.
- Expose the per-bit consequence of `addFromPrefixes` once, using `BitVec.getLsbD_cons` on the private bus assembly. A prefix circuit then needs only to show that evaluating each generate/propagate expression produces the corresponding Boolean pair. The four network proofs split on the same stage decisions as their existing implementations. Keep `simp only` in those steps; unrestricted `simp` can change a symbolic zero word from `0` to `0#w` and keep a matching induction hypothesis from firing.
- Give the gate evaluator the explicit name `Bool.xor` for its Boolean operation. Inside `Gate.eval`, bare `xor` resolved to the gate constructor. The aligned-span helper and its positivity theorem let the Brent–Kung and Han–Carlson circuit distributions share indices and decreasing measures.
- The graph extractor assigns wire numbers bottom-up and reuses identical flat nodes by matching the opcode and child wire numbers. The shared evaluator visits each node once. To prove `sharedNetlist_eval`, maintain that smaller indices supply every node's operands and that appending a node preserves the previous evaluated prefix. Use `Array.foldl_push` for the new node and `Array.foldl_induction` to prove the evaluator produces one Boolean per node. Reusing the result of `findIdx?` requires the indexed node equality, obtained by searching with `decide` and applying `Array.findIdx?_eq_some_iff_getElem`. The tests also compare graph and expression evaluation on all widths up to four in the circuit regressions, with exhaustive graph checks at width four.
- Lean 4.36.0 reports only `propext` for the full-adder circuit equivalence and `propext` plus `Quot.sound` for the word-level circuit equivalences.
- **Reuse the compressor for word-level half adders.** Specialize the weighted sum theorem to a zero third word. Simplification removes the zero XOR and every AND with zero, leaving the propagate and generate words without repeating the width induction.

### Diagrams

- **Display checked visual assets offline.** Narrative figure references resolve only to named local SVGs. The renderer embeds them as data URLs and still treats arbitrary image tags as inert text. The optional Graphviz script checks that every displayed prefix join combines adjacent intervals and that the last level covers every prefix.
- **Preserve the tutorial in source.** Keep the explanation, alternate text, and trace of each small circuit in the corresponding Lean narrative. The diagram generator handles geometry, and the chapter manifest orders the text and the evaluator proofs.

## Multiplication and Booth recoding

- **Use the low signed prefix for the radix-2 invariant.** `BitVec.setWidth_succ` expresses a wider prefix as `cons` of the new high bit and the previous prefix. `BitVec.toNat_cons'` gives its unsigned sum. With `BitVec.toInt_eq_msb_cond`, subtract the top bit at weight $2^n$ to get the signed-prefix change. `grind` handles the resulting products of symbolic bit weights after the casts and power-of-two recurrence are normalized.
- **Use the successor equations before doing algebra.** Keep the bit below position zero in a private accessor with equations at zero and successor. One `simp` call then reduces the overlap between adjacent radix-2 digits while grouping them into radix-4 and radix-8. `BitVec.toInt_setWidth'_of_lt` handles zero extension with a spare sign bit. `simpa` bridges its proof-carrying operation to `setWidth`.

### Radix-4 recoders

- Use two successive applications of `BitVec.setWidth_succ` and `BitVec.toNat_cons'` to obtain the unsigned two-bit prefix equation. This exposes the shared factor `2 ^ (2 * i)` without custom slice division lemmas. Unfold one digit in the induction step, expand the next weight by `Int.pow_add`, and use `grind` to normalize the remaining ring equality. The same proof shape works for the carry-save two-signal boundary term and the static single carry.
- The carry-save `gamma` signal at one position depends only on the previous chunk. The `delta` signal depends on that previous chunk and the earlier `gamma`, but it has no recursive dependence on `delta`. Keep a separate top digit so zero-padded chunks clear the outgoing carry while the nonnegative digit absorbs the preceding one. This gives the full value at widths `w ≤ 2*n` with `n+1` digits.
- When turning a digit bound into a finite truth table, unfold only the successor equations `gamma.eq_2` and `delta.eq_2`. Unfolding both definitions with plain `simp` exposes matches at symbolic indices and prevents generalizing the two incoming flags as Booleans. The narrower unfolding leaves a closed decision problem after the six case splits.
- During the static-limit proof, `omega` treated an `Int` power and the `Int` cast of the corresponding `Nat` power as different atoms. Bind the weight as a `Nat` and use `change` to make both occurrences casts of that same weight before calling `omega`. The resulting inequalities reduce to comparing the high base-4 chunk with 2.
- Pack a static word in one traversal by maintaining the previously packed bits and incoming carry. Appending a two-bit word yields width `2 + 2*n`, so cast it to `2*(n+1)` at the boundary. Slice proofs simplify with `BitVec.extractLsb'_cast`, `BitVec.extractLsb'_append_eq_left` for the newest chunk, and `BitVec.extractLsb'_append_eq_of_add_le` for an earlier chunk. Lean reserves `prefix` as a keyword, so use `previous` for a local name.
- The width-parametric weighted-sum proofs use the ordinary Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The packed slice theorem uses `propext` and `Quot.sound`. Regression probes cover the legitimate `mu = 4` static transition and a carry beyond two 32-bit operands.
- **Assemble an arbitrary number of rows.** A round only recurses on the tail following a triple. Its length decreases by at least one on a list of three or more rows. The resulting well-founded reducer uses the same length proof for its correctness induction. Move the compressor equation into `BitVec.ofNat` to reason modulo the output width, then reuse the ripple-adder low word for the final two rows.
- **Select signed multiples by constructor.** Lean can reduce pattern matching on `Int.ofNat` and `Int.negSucc` directly. Prove the magnitude table for five entries and lift it with `BitVec.ofInt_neg` instead of normalizing both `natAbs` and a sign conditional separately for every signed digit.

### Corrected multiplication arrays

- Figures 9.4 and 9.5 have the same correction arithmetic. If the radix is `2^step` and the payload bias is `2^(w+extra)`, the first row's correction is one radix times the bias minus one bias times the negative flag. In a later row it is one less radix times the bias minus one bias times the flag, all at the digit weight. Combine the extra payload bit and step choices by parameters in the private theorem. The public radix-4 and radix-8 definitions instantiate those parameters.
- Keep raw unsigned row values in `Nat`, then cast to `Int` to show that the weighted flags cancel and the bias telescopes to one output period. `Int.natCast_sub` requires explicit bounds for each field, including the complement calculation from `BitVec.toNat_not`. To convert the final equality back to naturals, use `change` to cast the full right side as a single natural, then `Int.ofNat_inj.mp`. Taking `Nat.mod` drops the bias directly.
- For the signed magnitude multiple, use `BitVec.msb_eq_true_iff_two_mul_ge` and its false counterpart to distinguish whether truncating `2 * x.toNat` subtracts one period. Case split with `cases sign : x.msb` rather than asking simplification to infer the opposite Boolean equality. Normalize both occurrences of the power of two to an explicit cast of one `Nat` variable for `omega`.
- The signed array needs one final row even though the unsigned arrays absorb the bias into their low row. The signed correction row contains the otherwise missing always-set bias bit and the last digit's completion flag. At a width of `w + 1 + 2*(n+1)`, converting the sum through `BitVec.ofInt_add` drops the single output period.
- The 9.2 radix-4 and 9.5 radix-8 payloads here compute magnitude selection by taking the low bits of `x.toNat * digit.natAbs`. This expresses the book's narrow partial-product quantity directly. In the compressor datapath, the selected-multiple theorem connects the shift/add multiplexer to that same arithmetic operation.

## SRT division and square root

- Store the current rational place alongside the quotient or root. The division and square-root decoding equations then reduce to polynomial identities plus `Rat.div_mul_cancel`. Induct on digits after proving each identity at one step. This makes the induction independent of the comparator.
- Scale the actual comparison threshold to an integer. A rejected comparison has a gap of at least one grid unit. Apply this integer fact before converting to rationals to handle either sign of the estimate error. The radix-8 division table shares rows between adjacent divisor bins, with four individual corrections in Figure 10.3.
- For a closed table statement quantified over `Fin`, use `decide +kernel`: ordinary `decide` can stop at the rational numerator. All 512 division cells check at both endpoints in around three seconds in the pinned toolchain. For the root table, each edge is affine in partial root and place. At the late radix-8 stages, prove it at four corners of its permitted strip. Keeping the place term in the drift bound also covers the exceptional row-one, digit-minus-three edge. The finite root certificates build in under ten seconds on the development machine.
- A square-root table row is fixed by the root after the first two digits. Re-indexing on the current approximation can select a different row and does not model the book. Carry distances from the partial root to one half and one as natural counts of current places. At an endpoint, the sign of the exact residual forces the next digit inward. In the interior the integer spacing is already larger than the greatest single correction.
- The radix-4 root row formula in the prose before Figure 10.4 uses a sixteenth unit, giving indices 0 through 8; the statement of Lemma 10.15 instead prints a factor of 64. Figure 10.7 and its radix-8 rows use sixty-fourths. The executable algorithms use the units implied by their actual tables.

### Radix-4 square-root selection

Figure 10.4 and the definition preceding it index the nine rows by $16(Q-1/2)$.
The factor 64 printed in the hypotheses of Lemma 10.15 instead sends the initial
root to row 32. The driver uses the factor 16, updates the row for two digits,
and reuses it thereafter. All three starred cells are checked against their
ordinary values on a different iteration.

For the exact-floor driver, the condition that a comparator chooses a digit
cuts the rational radicand interval at $Q^2+um/128$, where $m$ is the threshold in
thirty-seconds. Intersecting these intervals for three digits allows a kernel check
of the exceptional row-one bound $113/192$ for every reachable prefix. The later
proof preserves an interval that shrinks around the current root and checks the
four corners of each row's comparison rectangle. The selector theorem also covers
external estimates satisfying the two directed comparison bounds of §10.5.

## Division using fused multiply-add

- **ROM index order.** Figures 11.1–11.3 lay out the lower four index bits
  as the rows and the upper three as columns. Flatten by `row = i % 16`
  and `column = i / 16`. The stored scales in order are 27, 17 and 12
  fractional bits, with the omitted minus sign on the linear coefficient.
  Lean's 128-entry array size proof needs a local higher recursion limit
  when reducible conversion evaluates the array literal. For concrete
  rational arithmetic, `decide +kernel` can reduce a closed proposition
  where elaborator-level `decide` gets stuck reducing `Rat.add`.
- **FMA is single rounding.** Use `roundPrecision mode precision (x * y + z)`
  and pass the negative denominator as one of the factors for a subtraction
  residual. The declared bit precision and the double schedule's initial
  24-bit toward-zero truncation live at call sites, so every intermediate
  rounding can be read against Definitions 11.2–11.3.
- **Near-two cases.** Lemma 11.7 prints `y3` but the last single-precision
  correction consumes `y1`. Check the seven cases against that value.
  The 1,027 double-precision computations require partitioning kernel
  reduction. A single exact rational evaluation reached over 6 GiB while
  still running. Blocks of 32 denominators plus a three-element final block
  allow separate reductions and a generic range-membership proof.
- **Reciprocal seed certificate.** For `b=(2^23+2^16*i+j)/2^23`, with
  `i<128` and `j<2^16`, the exact seed numerator over `2^58` is
  `(c0 << 31) - (c1*j << 18) + c2*j*j`. Checking the four coefficients
  in the degree-three Bernstein basis on `0 ≤ j ≤ 65535` certifies each
  row in a single pass. The positive polynomials cover both binade
  endpoints and the signed error inequalities after reserving half a
  rounding step. `grind` verifies the polynomial basis identity and
  combines linear inequalities once equivalent products use matching
  syntax. `rcp24_correct` maps every normalized exact input to its row
  and low digits, then uses the nearest-even half-step bound.
- **Numeric identities without Mathlib.** `decide +kernel` works on exact
  closed power-of-two identities and fixed-precision constants. For
  symbolic Rat products, prove any needed distributivity or rearrangement
  as a separate equality by `grind`, then explicitly rewrite inequalities
  before the linear part. This was important for relative rounding error
  and quotient correction. Before rewriting a denominator in a schedule,
  expand local lets such as `y0` that depend on it. Otherwise elaboration
  may try to prove definitional equality of two seeds with different
  denominators and exhaust heartbeats.
- **Binade boundaries.** Lemma 11.4 uses exponent minus one even for
  `a = b`. When the unrounded correction crosses the limiting power
  of two, prove it falls strictly inside that power's neighboring
  nearest-even cells. Their spacings differ by a factor of two.
- **Near-two proof interface.** The general error theorem can take any
  nonnegative integer count `d` whose value times `2^(-2*p)` bounds the
  unrounded error. With `d=1027` at precision 53, normalized grid
  exactness gives a clean split between denominators below the excluded
  interval and those in the kernel-checked range.
- **Build measurements.** The isolated chapter-11 dependency cut completed
  a clean build in about 80 seconds on the local host. The 1,027-case
  certificate took 66 seconds. The warm verifier, including compiled and
  source audits, took about 2.7 seconds. The final quotient theorems and
  reciprocal check depend only on `propext`, `Classical.choice`, and
  `Quot.sound` in the pinned toolchain.
- **Preserving the final rounding decision.** Work in units of the quotient's last bit. If the normalized divisor has integer significand B, the ideal index is Q + E/B, with integer residual E satisfying |E| < B < 2^p. The reciprocal approximation perturbs E by the multiplicative factor b*y. Integer spacing suffices to prove strict comparisons with every integer and half-integer threshold simultaneously. If the ideal quotient landed on a halfway threshold, the odd midpoint numerator would force 2^p to divide B. Lean checks this step using Int.gcd_pow_left_of_gcd_eq_one. This proof handles either sign of the residual and works for all seven implemented modes.
- **Across a binade boundary.** Transfer the two binade-endpoint comparisons before invoking roundPrecision. The proof thus selects the actual grid on which both numbers are rounded. When the residual vanishes, the quotient and its correction coincide exactly, including at a power of two. When a precision-rounded result itself carries out of its current significand, the endpoint index 2^p is exactly representable using the doubled place and index 2^(p−1).
- **Precision versus exact subtraction.** Rounding exact values back to themselves and proving that every rounding output is p-exact are distinct lemmas. The final FMA uses both. The former ensures its subtraction residual survives the first FMA; the latter certifies that the previous quotient approximation is a valid input to Markstein's theorem.
- **Single-precision composition.** Use the bound d = 7 for the away-from-two branch so its complement is exactly the seven already certified significands. The source computes a sharper intermediate integer d = 6; the looser bound meets the same strict final criterion. The faithfulness lemma uses (q−a/b).abs and the correction theorem uses (a/b−q).abs, so bridge them once with Rat.abs_neg.

## Architectural interfaces and word invariants

- Check printed exception and rounding conventions against the executable companion. The Arm model uses the FPSCR order of ACL2's `fpscr-rc` and the inexactness test of `arm-post-comp`. The half-precision output-flush exception follows §14.3. An architecture result is optional when the checked finite encoder is used. A proof of a rounded value and a proof that encoding succeeds have distinct obligations.
- Use `BitVec.toInt_sshiftRight` and `Int.shiftRight_eq_div_pow` for the signed selector. Euclidean integer division gives the required floor on a negative remainder. Use `BitVec.ofInt_add` and `BitVec.ofInt_mul` for modular intermediates, then prove the final signed interval before decoding with `BitVec.toInt_ofInt_eq_self`.
- Generalize the fraction width when proving a leading-bit product identity. The width-generic proof uses `Nat.pow_succ` and the operand bounds. The binary64 case then instantiates it at 52 bits. Reducing concrete wide constants throughout the nonlinear goal was substantially more expensive on the pinned kernel.
- For high-slice estimates of a redundant remainder, introduce integer representatives, the wrap count, and the quotients and remainders at the slice boundary. `omega` can prove the low-tail interval on these integers. Use `Rat.intCast_lt_intCast` with explicit cast rewrites when transferring the result to the recurrence.
- A modular compression identity alone gives a residue class for the next remainder. Chapter 21 also needs the precision-dependent sign and carry repair. For example, take the two input rows equal to `2^54`, with divisor `3 * 2^54` and digit 1. The target remainder is `2^54`, while the signed sum of the two raw compressor outputs is smaller by `2^57`. The upper-bit repair and signed-lift proof recover the missing multiple of the word period. [Radix-2 word repair](../FormalArithmetic/Datapath/Radix2Words.lean)
- For packed lanes, split the small `Fin` index before rewriting with the extract-and-append lemmas. A bit-vector decision tactic can treat definitionally equal indexed applications as independent opaque words. A componentwise extraction proof gives the lane contract directly.
- In the clock-to-digit proof, keep setup separate from the repeated schedule. The Chapter 18 and 21 observation indices become `1 + 2*c` and `1 + 3*c` after setup. Chapter 20 counts selector decisions from its own initialized root and clips the last pair to its digit budget. Reuse the recurrence theorem at that count.

- The AArch32 source conventions are recorded alongside their implementations. Lean reads the FPSCR rounding field in hardware order, as in ACL2, and follows §14.3 for half-precision output flushing. The x87 model follows Table 13.1 for reserved precision control. The Chapter 5 default NaN has sign zero under Definition 5.23, which matters in the NaN-precedence tests. The binary32 and extended-format bit patterns are regression cases.

### Rounded results and encoded writeback

The encoding existence proof constructs a word from the exponent field
and the integral coefficient. At the upper endpoint of the subnormal
grid the coefficient is exactly the leading-bit weight, so exponent one
and a zero fraction encode the answer. This includes the explicit leading
bit case without a separate rational decoder. Show that each rounding
branch lands in one of these representable cases before composing
writeback. For lane dispatch proofs, reduce outer `let` bindings with
`dsimp only` and keep the classifier opaque when applying the finite
or special result lemmas. Unrestricted unification can otherwise unfold
rational classifiers while trying an irrelevant result case.

## Typed ports and clocks

- Use `abbrev Ty.denote` to expose the bundled `Bool` and `BitVec` instances at an indexed type. An `Env` is a function of a typed reference with an implicit type argument. Add an explicit `Env` annotation where equality or a local binding would otherwise specialize that argument. To prove equality after extending an environment, use function extensionality and case-split on the reference.
- The lowering proof uses a continuation with a renaming from the old input and wire context into the enlarged context. The connection lemma for the graph preserves that renaming through each appended node. This lets a local binding produce one wire and keeps later uses of the binding on the same reference.
- Scoped Lean notation can emit `ParserDescr` or `TrailingParserDescr` declarations with source ranges. The audit still checks their axioms, and the math inventory counts the syntax tree, semantics, and proofs. Keep a syntax keyword such as `next` scoped to the examples that use it.
- The parallel-prefix proof uses `BitVec.getLsbD_shiftLeft` with both width and source-index guards. Near the low end, `Nat.testBit_two_pow_sub_one` explains the low mask that supplies the neutral propagate bit. Compare the carry pairs only through the modeled width, since out-of-range word reads and the unrestricted mathematical recurrence can differ.

## Binary64 multiplication and scaling

Number each row's columns at the final 106-bit weight before modeling the
compressor graph. The two correction rows and each complemented Booth
row then participate in the same modular conservation lemma. Removing
each selected wire before selecting the next one keeps the indices
meaningful. Lean needs the explicit `BitVec.toNat_cons'` step when
recovering the restored significand's leading bit. The graph preserves
the result columns at a uniform width.

Use `Nat.log2_eq_iff` to bound a normalized coefficient before writing
its low 105 bits. For tiny results, separating the shift into a quotient
and a remainder gives the 105-bit interval and the exact sticky test.
Dividing that coefficient by a further power of two derives the high
53-bit interval in Lemma 16.8. Name the division slices before calling
arithmetic lemmas. Rewriting nested casts of concrete powers can cause
`omega` to expand too much, while `Nat.le_antisymm` and
`Nat.add_left_cancel` use the established quotient facts directly.
The overflow branch fixes the record fields left unspecified by the
lemma to zero, and the sign remains the product sign.

For FSCALE, put the effective exponent field in a typed local definition
before rewriting the branch discriminator. This keeps the dependent
`doubleFormat.width` from obstructing rewriting against `BitVec 64`.
The ordinary signed sum cancels its bias. The two extreme cases tie to
the shared Arm result by uniform rounding and exception behavior.

## Binary64 addition and FMA

Detect discarded bits by reversing the logical right shift and comparing
with the original word. The reverse shift cannot wrap because the retained
quotient times the power of two is at most the original magnitude. Prove
this once with `Nat.div_add_mod` and `BitVec.toNat_shiftLeft`, including
distances beyond the word width. Keep `BitVec.toNat_sub_of_le` for the
separate subtraction proof. In the opposite-sign path a nonzero discarded
tail means the retained result needs an additional borrow to be the floor.

For rounding, group the exact values strictly between consecutive packet
coefficients. Any eventual grid with a step of at least two packet units
has integer retained-index and midpoint cuts. Two values inside the same
unit have identical retained index, guard, and nonzero sticky flags. This
lets the proof use the packet coefficient plus one-half unit as a common
representative when sticky is set. `exponent_of_interval` derives equal
binades from `Nat.log2` of the retained coefficient. Agreement of rounded
data, inexactness, sign, and tininess then gives equality through
`Arm.finish`, including overflow, flush, and status updates.

The bounded result assumes prepared ordered magnitudes. An exponent
distance of at least two follows from sticky on the far path, and the
leading bit of the normalized larger operand then puts the retained result
at bit 105 or higher. This proves the output grid is sufficiently coarse
on both normal and subnormal outputs. The book's additional far-subtraction
left shift can be omitted in this word packet because the rounding theorem
uses the coarser alignment grid. The register model carries the finer
packet and exposes both rounding masks at its first edge. [Register proof](add-schedule17-lean-notes.md) · [Bounded alignment](../FormalArithmetic/Datapath/NearFar64.lean) · [Scheduled encoding](../FormalArithmetic/Datapath/ScheduledAdd64.lean)

### Exact and sticky product handoff

The multiplier supplies a signed magnitude interval, with clear sticky
certifying equality at the lower endpoint. For an exact handoff, use the
same normalized, ordered 106-bit input records as FADD. Exponent fields
zero and one share a grid, so compare both with the same effective
exponent. The sign is forwarded separately to the architectural zero rule.

An inexact multiplier handoff is tiny. Its grid is `2^-1127`. Every
finite binary64 addend is an integer multiple of that grid. Translate the
product's open unit interval by this integer; for a negative product,
reverse the endpoints and use the complementary fractional part.
The interval can extend into the lowest binade with retained magnitude
zero. In that case the small unit gives tininess without needing a
`Nat.log2` bound. The actual lost tail and any interior representative
choose the same rounded value and flags. The endpoint uses the midpoint
of that interval in the sticky branch, while the exact branch executes
the bounded alignment and cancellation stages.

The exponent-overflow bit implies an exact product of magnitude at least
`2^1025`. A finite addend cannot cancel it down to `2^1024`. Use the
shared rounder on the signed threshold to preserve rounding-mode-dependent
overflow results and cumulative flags.

A single accessor for the shared Arm input flush stage lets both scheduled
instructions admit finite operands under either setting of FZ. Keep its
effective word and updated FPSCR together while classifying each operand.

## Radix-8 division

The radix-8 look-ahead path uses a 65-bit pair before shifting by three
bits. Its congruence becomes a 68-bit congruence after the shift, which
is the period discarded by the ten-bit estimate. Keep the wrap count
as an integer witness. This makes the second estimate proof depend on
the accuracy interval of the arithmetic intermediate result and the
previous word rows, while each word shift and compressor retains its
own bounded width.

For the repeated feedback proof, keep the current 71-bit difference and
the older 68-bit relation in one invariant. The first difference follows
from modular compression. The older relation is the preceding word update
viewed at the smaller modulus. The exact dividend equation is a separate
invariant of the decoded arithmetic state and yields a quotient error
bound at any observed clock.

The paired circuit's digits need only be admissible. They can differ
from those of the exact-floor estimator. For final rounding, prove
that both paths give the same truncated coefficient and exactness at
their common grid. The on-the-fly predecessor resolves a negative
residual, and its 56-bit width is justified by the bound of nine
iterative clocks.

### Six-stage power-of-two detection

The source maintains an occupancy word and one flag word per completed
stage. Prove the occupancy bit, zero-group flags, and exact-one acceptance
against the same unbounded `Nat` count for each live position. The count
adds across the paired position `h+j` while flags still use the source's
bounded OR and XOR operations. Keeping a separate prefix-sum lemma lets
the final one-bit group inherit the population count of the whole input.

For the negative transform, factor the unsigned two's-complement residue
of a negative power into `2^k * (2^(w-k) - 1)`. The existing
`Nat.testBit_two_pow_mul` and `Nat.testBit_two_pow_sub_one` lemmas expose
the run of one bits. For the converse, prove that shifted XOR determines
bit zero, then recover bit `j+1` by cancelling the already recovered bit
`j` with `Bool.xor_right_inj`. The kernel proof works for symbolic
widths, including the minimum representable signed word. [Power-of-two detector](../FormalArithmetic/Datapath/PowerOfTwo19.lean)

### Division ports, phase history and signed quotient writeback

The Chapter 18 input row represents the normalized dividend divided by eight, with 67 fractional bits. The divisor row represents the divisor itself on the same grid. Prove these equations before invoking the predictor proof. The six-bit ROM index can then be obtained from bits 65 through 60 without a division in the implementation. Retaining the guard grid until the subnormal shift is known avoids a second rounding at the normal boundary. The normalized power-of-two shortcut and the iterative path supply the same fine coefficient and exactness contract.

A single-decision integer clock must save its incoming row pair and its selected digit. Feeding a later full clock a fictitious second update breaks the look-ahead history even when the schedule has the right total digit count. In the signed output proof the six-bit low suffix for the incremented word ranges from −35 to 40. Its sign selects the old quotient or predecessor before concatenation. Prove the maximum-width bound separately. A demand of 21 post-setup digits forces the non-power divisor to have magnitude 3, 5, 6 or 7, so its normalized value is at least five eighths and all three signed candidates fit.

The physical FPSCR interface in Theorem 18.1 has a second representation boundary. A run with caller status and a run with only FZ, DN and the two rounding bits must choose identical branches. Track equality of control bits 22–25 and the equation that the caller's result status is its original FPSCR ORed with the other run's low byte. Raising any low-byte mask preserves both facts. This proves independent flag outputs even if an exception was already set at entry.

## Radix-2 word division

- The exact selection invariant is the sum of the two signed 57-bit rows, in units of $2^{-55}$. The interval for the sum makes the selector's integer estimate fall between $-5$ and $3$. The upper repair certificate has only two three-bit inputs. Quantify over `Fin 8`, expose a `Decidable` instance for the certificate, and use `decide +kernel`. Extend and trim the actual word values with `BitVec.getLsbD_signExtend`, `getLsbD_setWidth`, and `getLsbD_append`.
- The pinned `bv_decide` inserts a native-evaluation axiom even for a successful bitvector proof. Kernel reduction of full-width reflected certificates consumed too much memory. Use the compressor's weighted-sum theorem, bit slices for the high fields, and `Int.bmod` arithmetic for the signed lift. All of the Chapter 21 result theorems then report only the standard Lean axioms.
- For a truncated complement, write the aligned divisor as a multiple of $2^b$, where $b$ is the fixed lowest column for the format. Expand shift and complement through `BitVec.toNat` and split by format. Use `simp only [rowCutoff]` to expose the literal exponent before `omega`. Unfolding alone leaves a constructor match in the exponent that the linear solver treats as an abstract term.
- The shifted carry has at least one more trailing zero than either input row. The carry inserted in the lowest active column can therefore be ORed into the carry word. `Nat.two_pow_add_eq_or_of_lt` gives its weighted addition law from the corresponding divisibility statement. The high bits of the repair leave those same low columns clear.
- Keep the quotient proof in a growing integer grid until final truncation. The word invariant stores that coefficient and its predecessor modulo $2^{55}$. The selected floor is guaranteed to fit in 55 bits by the normalized ratio and clock count, even if the uncorrected coefficient reaches the modular boundary. Either remainder endpoint $0$ or $-D$ gives an exact corrected prefix.
- Normalize the operands by shifting the leading one to bit 55, and keep the shift in the operand exponent. The actual quotient binade uses one additional comparison of the aligned words. Select the normal or subnormal rounding grid before using the certified guard and sticky bits. The Chapter 18 dispatch and encoding helpers carry the same cumulative FPSCR convention through both divider implementations.
- Scalar double precision and scalar or packed half and single precision share the encoded dispatcher. The word setup uses the signed pair $(X,-D)$, and the quotient prefixes use integer units of the current place. The top-level equality compares data and the cumulative FPSCR to the Lean Arm architectural reference. The exact RAC initialization and individual RTL signal traces are separate comparison targets.

## Graphics FMA

- The companion RAC `computeAddends` uses a 113-bit register and different initial positions when c is selected. Lemma 22.8 exposes its arithmetic content as the quotient and remainder of the smaller-exponent coefficient extended by two bits. The Lean code takes the already-selected operands and exponent difference, computes the quotient and sticky, and inserts the bias and conditional complement.
- Severe cancellation with a nonzero discarded tail is a separate output path. For equal retained terms the pre-increment sum is `2^52 - 1`. A sticky-enabled increment wraps the low 51 bits to zero before complementing them, so the raw magnitude is all ones. Its floor as an exact magnitude is zero. Never use the raw field for this case. The alignment theorem encodes the bypass explicitly and proves sign, floor and exactness on the fine integer grid.
- Use `Nat.mod_add_div` with an explicit quotient and remainder to separate alignment arithmetic from wide word arithmetic. For the subtraction case with a positive tail, the predecessor contributes one full unit and the strict remainder inequality supplies both rounding bounds. `graphicsAlignment_value` recovers the signed rational result from the same fine-grid numerator.
- `LZA52` retains the adjacent-window mask of §8.3 at bits 50 through 1. Its raw mask is precisely the existing 51-bit Chapter 8 prediction sliced with `extractLsb' 1 50`. Prove the shift error using the Chapter 8 high-propagate theorem on subtraction, but use a separate per-bit proof for same-sign addition, whose high column generates. The highest occupied coefficient bit breaks the continuation pattern and the sum can rise by at most one bit.
- Treat marker insertion independently of anticipation. An OR with a single bit raises the mask's leading index to the maximum of its old index and that bit position. The CLZ tree computes the count on the padded mask. Bit 77 of the widened result detects exactly a leading index of 77, and correction returns the minimum of the exponent clamp and exact leading shift. The generic subtraction theorem uses a marker premise when the retained magnitude is one. For normal inputs the near and far bounds eliminate that case.
- The exponent-field wrap is avoided in the saturation proof by comparing rational values at their true signed scale. A finite binary32 input is a multiple of `2^-149`; its product plus addend lies on `2^-298`. The coarse bound `2^260` is enough for the negative clamp, so no exact extremal representable value calculation is needed there. Use `roundPrecision_abs_base` for positive saturation and classify the rounded subnormal tail explicitly for negative saturation. This also handles to-odd.
- Rewriting conditionals over `Option (BitVec singleFormat.width)` with `rw` can fail even when the printed patterns match, since the result is stated as `Option (BitVec 32)`. `erw` resolves the width aliases and then `rfl` closes the residual equality. Use `decide +kernel` for closed rational inequalities and constants. This avoids native evaluation axioms.
- The scale-saturation and totality theorems use the exact arithmetic reference for every numerical input. The structural path composes the alignment, predictor, rounding and output mux for normal encoded operands. The prepared interface makes its marker and inexact-shift conditions explicit.

### From the prepared adder to packing

- Keep the raw 78-bit shift and correction bit together. If we denote the corrected shift by $q$ and the over-shift flag by $b$, the raw word has value $m2^{q+b}$. The source slices at $52+b$ to divide out this extra factor on both the quotient and remainder.
- Prove the half-grid quotient and exactness once. For an exact alignment, the original coefficient is already exact; for an inexact alignment with $q\le52$, the guard grid is at least as coarse as the original coefficient grid. In the latter case, $2^q$ divides $2^{52}$, and the half-grid interval containing the retained coefficient also contains the open unit interval following it. This makes the aligner sticky flag sufficient. Reuse `Radix8.roundGuarded_correct` for the parity, midpoint and directed-rounding cases.
- The largest subnormal reaches the smallest normal through a carry from just the fraction field. A normal binade carry doubles the effective step, so the restored coefficient is halved. Prove the actual packed word by pulling out the carry with `Nat.mod_add_div`, then show its fields decode to the exact rounded value. `encodeFinite_roundTrip` recovers the same implicit-format fields.
- Nat and Int guard/parity comparisons are not definitionally equal even after pushing casts through division and modulus. An explicit lemma equating their `decide` Booleans avoids relying on broad simplification. For rational scale comparison, local multiplication associativity/commutativity instances support an `ac_rfl` rearrangement around two scale inverses.
- The prepared example for $1+1$ yields `0x40000000`. A carry at the subnormal boundary yields `0x00800000`. Carry at the overflow boundary reaches infinity in nearest-even mode and the largest finite word in toward-zero mode.

### Output selection

Treat the 25-bit retained value as a half-unit coefficient. The two interval
inequalities determine the binary32 rounding grid without evaluating a
logarithm on every significand. Below bit 24, the predictor's exponent
clamp fixes the half-unit weight at `2^-150`. Above it, the exact magnitude
sits inside the binade given by that bit. This makes the rounded value
and inexact flag agree with the reference before ordinary packing.

Use a 25-bit coefficient and an unbounded exponent in the packing
invariant. The final increment can create exponent 255 even if the
input exponent was 254. The overflow proof separates the carry case
from an already large exponent, then compares both endpoints with
`2^128`. The finite proof uses encoder soundness and the maximum
magnitude of a finite decode. It does not need to reprove bounds on
the rounded rational from the guard and sticky cuts.

A difference at an exponent gap of zero or one has no alignment tail
because both significands have two low zero bits. A nonzero near
difference is therefore at least two alignment units. A gap of two
can still cancel 24 leading positions for normal binary32 operands.
Keep the upper bound `2^48 - 2^24` on physical input coefficients so
that the retained magnitude is at least `2^24` and the normalizing
shift does not exceed 52. The chapter includes a checked example at
that bound.

### Subtraction and alignment

- At exponent gap two, a large exponent does not imply that the result is far from cancellation. Use the source width bound on the *other* coefficient as well. Both its possible constructions are at most `2^48 - 2^24`: a restored 24-bit significand times another 24-bit significand, or a restored significand shifted left by 24. Together with `large ≥ 2^46`, this leaves at least `2^24` grid units. The checked extremal example requires a physical normalization shift of exactly 52.
- For gaps zero and one, retain the two low zeros from preprocessing: the alignment dividend is `4*small`, which has no discarded remainder. With unequal inputs the exact retained difference is at least two, including when the exponent-selected first operand has the smaller magnitude. This eliminates the LZA unit-marker premise even for severe near cancellation.
- In an exact near subtraction the all-propagate flag is stronger than a bound on the numerical packet. For operands `x` and `~~~y`, rewrite the all-propagate equation using `BitVec.not_xor_right` and `BitVec.xor_eq_zero_iff`; the biased words compare equal precisely when `large*2^distance = small`. Apply the positive binary scale from `graphicsAlignment_value` to transfer this condition and the arithmetic sign to the original value.

### Encoded normal operands

- Restore the 24-bit significand from each normal encoding and preserve the source exponents: the product exponent is the sum of the stored exponents plus two, and the addend exponent is its stored exponent plus 128. The selected sign comes from the term with the larger exponent, with ties selecting the addend. The subtraction control is the XOR of the two term signs.
- The normal-input constructor proves the ordering and the coefficient bounds $2^{46}\le m\le 2^{48}-2^{24}$ for both prepared terms. The upper bound is stronger than simply fitting in 48 bits and is needed at subtraction gap two. The aligned difference is then at least $2^{24}$, so an inexact alignment cannot shift a discarded bit through the guard. Same-sign addition needs at most 28 shifts. A gap of zero or one makes two-extra-position alignment exact, gives the hardware severe flag exactly at cancellation, and leaves magnitude at least two otherwise. Thus the rare unit-magnitude normalization marker premise is discharged for every normal operand triple.
- For the early tiny test, bound the absolute value of either signed combination by the sum of the positive prepared terms, and bound each by $2^{48}$ times the selected exponent scale. Use the hardware sign and severe flags even before normalization, since near subtraction can reverse the selected sign. `graphicsTinyWord` is the low one-bit increment of the signed zero word, and its four increment/sign instances agree with the verified tiny reference.
- `graphicsNormalWords_correct` composes exact normal decoding, one round, sign and cancellation, early tiny, normal/subnormal packing, overflow, and scale saturation for three normal binary32 encodings. It covers all signs, exponents, rounding modes and scales without additional premises. The independent `graphicsFMAWords_scale_correct` proves exact-reference agreement for all numerical encodings. Source-shaped admission of zero and subnormal operands remains separate from the proved all-normal structural path.
- Width aliases can make printed `ite` equations appear identical while `rw` cannot instantiate the width under implicit transparency. `erw` followed by `rfl` closes this pattern. Isolate Boolean identities such as the cancellation sign in a small lemma with free Boolean variables. Splitting dependent field projections inside the entire raw proof caused unnecessary elaboration work, while the standalone lemma lets the final theorem compile using the default heartbeat limit.
- A useful set of executable probes covers $1\cdot1+1$, exact and negative near cancellation, far subtraction, a subnormal result, early tiny rounding in both directions, both signed scale clamps, and the late carry into infinity. The corresponding test words include `0x40000000`, `0x80000000`, `0xb4000000`, `0x41700000`, `0x00000002`, `0x00000001`, `0x80000001`, `0x7f800000`, and `0x7f7fffff`.
