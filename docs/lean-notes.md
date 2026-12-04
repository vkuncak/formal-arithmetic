# Lean development notes

Add an entry when a Lean experiment changes a proof or representation decision. Name the relevant declaration or tactic and include enough to reproduce the observation on the pinned toolchain.

## 001 · Ripple-carry adder

- **Toolchain.** Lean 4.36.0 at commit `611c117b` supplies `BitVec`, its `Nat` interpretation, and `omega`. The dependency-free Lake package has a library and a test root. `lake build` checks both, and the verifier runs the declaration audit explicitly because the report is a generated file.
- **Reader source.** Jech’s `Orders.lean` opens with a `/-! ... -/` module comment that defines notation and introduces the subject before any declaration. Its `/-- ... -/` comments use bold fields for the source location, mathematical definition or statement, proof idea, and Lean representation. Use the same structure for arithmetic, with worked examples in the narrative and links from progress items to checked definitions and theorems. [Jech Chapter 2 example](https://github.com/vkuncak/jech-formal/blob/d1e620e5f5ba43c73579f1689542a2fde6886944/Jech/Chapter02/Orders.lean)
- **Keep the mathematical explanation visible.** Put the contract and proof idea in the module narrative. The reader folds declaration metadata and source. Write a fully qualified Lean name in backticks when the same basename could appear in two modules. The progress ledger links each completed item to theorem anchors from the compiled audit.
- **Expose the next bit of a prefix.** `BitVec.setWidth_succ` expresses the low `n + 1` bits as `BitVec.cons (x.getLsbD n) (x.setWidth n)`. Apply `congrArg BitVec.toNat` and simplify with `BitVec.toNat_cons'` to expose the sum of the low prefix and the weighted bit. The unprimed lemma uses bitwise OR. At the full width, `BitVec.setWidth_eq` removes the resize.
- **Prepare symbolic products for `omega`.** Scale `fullAdder_correct` by `2 ^ n` using `congrArg`. Distribute the product and align the factors using `Nat.mul_add`, `Nat.mul_assoc`, and `Nat.mul_comm`. Once identical weighted terms appear on the two sides of the invariant, `omega` can finish by combining linear equalities.
- **Handle the empty prefix directly.** `BitVec.toNat_zero_length` simplifies the base case. The empty addition passes its carry through, which makes the widened equation hold at width zero. `getLsbD` returns false past the input width, so the private prefix theorem can quantify over all prefix lengths without an index side condition.
- **Check execution separately from the generic theorem.** Boolean case splitting and `decide` prove the full-adder identity. The ripple theorem uses only `propext` and `Quot.sound` in its transitive axiom closure. The regression suite uses `#guard` for executable comparisons against quotient and remainder. A local `#eval` also propagated a carry through a 1024-bit all-ones word. The implementation allocates a new prefix per step, so measure allocation before adopting it as the fast path for very wide words.
- **Inspect compiled declarations before filtering names.** `Environment.getModuleIdxFor?` identifies the module a constant came from. In an isolated test, `native_decide` inside a private regression theorem introduced an axiom with a generated name. The audit checks project axioms before collecting the public declarations for the reader, so such a proof fails verification. Use `bash scripts/verify.sh` to create the report directory and regenerate the audit on warm Lake builds.

## 002 · Carry-save compression

- **Reuse the column identity with word operations.** `BitVec.cons_xor_cons`, `BitVec.cons_and_cons`, and `BitVec.cons_or_cons` move a shared Boolean operation across a head bit and the low word. After splitting the three inputs with `BitVec.setWidth_succ`, use these rewrites and `BitVec.toNat_cons'` to recover the same three-bit expression as `fullAdder_correct`. The executable compressor calls word operations directly. The induction consumes one column at a time.
- **Keep the carry word unshifted.** Give it weight two in the `Nat` theorem. For a datapath that wants to shift the raw carry, widen it first. The worked four-bit example represents 28 as `2 + 2 * 13`. Shifting 13 at width four yields 10 and discards the top contribution.
- **Match the simplifier’s product orientation.** With `Nat.shiftLeft_eq`, the compressor’s new high-bit weight appears on the right of the bit value. Multiply the full-adder identity on the right by `2 ^ w` before distributing with `Nat.add_mul`. The audit again reports `propext` and `Quot.sound`. The small-width tests check each output column as well as the total, since distinct pairs can have the same weighted sum.

## Earlier toolchain checks

- **Exact arithmetic.** The pinned `Init.Data.Rat` has a normalized numerator and positive denominator, integer powers, floor, ceiling, and order lemmas. Start the floating-point reference layer here. Give quotient specifications an explicit nonzero divisor hypothesis because division is total in Lean. [Lean rational arithmetic](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Rat/Lemmas.lean)
- **SAT proof dependencies.** In Lean 4.36.0, the SAT-backed paths of `bv_decide` and `bv_check` call native evaluation for the LRAT certificate. An on-disk certificate takes the same path. Preprocessing may solve a goal before it reaches SAT. Check the compiled declaration’s transitive axioms to distinguish the cases. Small Boolean goals can use `cases` or kernel reduction with `decide`. [Lean bit-vector prover](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Tactic/BVDecide/Prover/Bitblast.lean)

## Booth recoding

- **Use the low signed prefix for the radix-2 invariant.** `BitVec.setWidth_succ` expresses a wider prefix as `cons` of the new high bit and the previous prefix. `BitVec.toNat_cons'` gives its unsigned sum. With `BitVec.toInt_eq_msb_cond`, subtract the top bit at weight $2^n$ to get the signed-prefix change. `grind` handles the resulting products of symbolic bit weights after the casts and power-of-two recurrence are normalized.
- **Use the successor equations before doing algebra.** Keep the bit below position zero in a private accessor with equations at zero and successor. One `simp` call then reduces the overlap between adjacent radix-2 digits while grouping them into radix-4 and radix-8. `BitVec.toInt_setWidth'_of_lt` handles zero extension with a spare sign bit. `simpa` bridges its proof-carrying operation to `setWidth`.

## Bit vectors and logical operations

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

## Prefix adders

# Lean observations from carry lookahead and prefix addition

- Represent an interval of columns by its lower endpoint and length. The spec `carryBlock bits lo len` folds `carryCompose` over that interval. The empty block has generate false and propagate true. This convention gives `carryBlock_append` without a nonemptiness hypothesis and makes each topology a separate interval proof. For arithmetic arguments, derive the equivalent endpoint version using `lo + (mid - lo) = mid` and `mid - lo + (hi - mid) = hi - lo`. State the endpoint ordering before passing the arithmetic to `omega`.
- Boolean identities close with `simp [Bool.and_or_distrib_left, Bool.and_assoc, Bool.or_assoc]`. The Boolean carry from `carryBit` agrees with the full-adder carry by the eight cases. In the shared unsigned sum theorem, scale the existing one-column equation by the column weight and feed the resulting linear combinations to `omega`. This lets `addFromPrefixes_correct` establish each complete adder once its prefix evaluator is proved.
- For Ladner–Fischer's alignment, use `Nat.mod_mod_of_dvd` to recover the remainder modulo half a block from the full-block remainder. In the upper half, `Nat.mod_eq_sub_mod` removes one half and `Nat.mod_eq_of_lt` removes the second remainder. Use `Nat.dvd_sub_mod` on the aligned base to evaluate the lower-half endpoint modulo the half-block size.
- Brent–Kung and Han–Carlson need a bounded version of the number of trailing zeros of the positive column endpoint. Compute its span by searching only the network depths for the largest power of two dividing `i + 1`. For the reduction proof, use `Nat.pow_dvd_pow`, `Nat.dvd_sub`, and `Nat.le_of_dvd` to show that the earlier child is aligned and subtraction stays in range. After reduction, each distribution step strictly decreases the high column because the span is positive. The direct recursive implementation follows the book's node dependencies. A stage table would save repeated work when evaluating shared children in software.
- Lean 4.36 warns on `if_pos` and `if_neg`. Use `ite_eq_left` and `ite_eq_right`. In symbolic power-of-two window proofs, `change` often exposes a definitional equality such as `2 ^ (k + (d + 1)) = 2 ^ (k + d) * 2` in a form easier to match than `rw`. The explicit `rfl` after simplification in the block-joining induction handles definitionally equal forms that simplification prints as `m + n` and `m.add n`.
- `#print axioms` on all five exact adder theorems reports `propext` and `Quot.sound`. The regression module compares quotient and remainder with natural-number addition exhaustively for lookahead widths 0–4 and all four network topologies at widths 1, 2, and 4. It also checks representative 8-, 16-, 32-, and 64-bit inputs, including every admissible Han–Carlson parameter for those cases.
## Exact grids and binary normalization (Chapters 1 and 4)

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

## Rounding (Chapter 6)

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
  the unrestricted precision result to the smallest normal. The
  threshold shortcuts and injected-sum tininess tests in 6.108 and
  6.110 remain separate proof targets.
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

## Format fields (Chapter 5)

- Match the sign bit with `BitVec.cons` and do all field extraction on the remaining word. Reassembling the exponent and significand then uses `BitVec.extractLsb'_append_extractLsb'`. The width alias can obscure this rewrite under tactic transparency. Expose its definition with `change` before rewriting.
- At exponent field zero, an explicit integer bit distinguishes the pseudo-denormal alias. When that bit is one, `BitVec.setWidth_succ` equates the stored significand to the fraction plus the leading weight. The corresponding normal uses exponent field one. This is enough to show exact decoding and sign are preserved by canonicalization.
- The exact rational encoder calculates a candidate from the normalized exponent or the denormal grid and checks its decoded value. The current soundness theorem covers every accepted candidate. Completeness for all representable finite inputs remains a separate theorem.
- **Derived instances in the audit.** The elaborator can assign a source range to a generated instance method such as `instReprRoundingMode.repr`. Audit its axioms before excluding an undocumented instance artifact from the reader inventory. The source audit still requires a match for every written instance.

## Multiplier arrays

# Lean observations from the two radix-4 recoders

- Use two successive applications of `BitVec.setWidth_succ` and `BitVec.toNat_cons'` to obtain the unsigned two-bit prefix equation. This exposes the shared factor `2 ^ (2 * i)` without custom slice division lemmas. Unfold one digit in the induction step, expand the next weight by `Int.pow_add`, and use `grind` to normalize the remaining ring equality. The same proof shape works for the carry-save two-signal boundary term and the static single carry.
- The carry-save `gamma` signal at one position depends only on the previous chunk. The `delta` signal depends on that previous chunk and the earlier `gamma`, but it has no recursive dependence on `delta`. Keep a separate top digit so zero-padded chunks clear the outgoing carry while the nonnegative digit absorbs the preceding one. This gives the full value at widths `w ≤ 2*n` with `n+1` digits.
- When turning a digit bound into a finite truth table, unfold only the successor equations `gamma.eq_2` and `delta.eq_2`. Unfolding both definitions with plain `simp` exposes matches at symbolic indices and prevents generalizing the two incoming flags as Booleans. The narrower unfolding leaves a closed decision problem after the six case splits.
- During the static-limit proof, `omega` treated an `Int` power and the `Int` cast of the corresponding `Nat` power as different atoms. Bind the weight as a `Nat` and use `change` to make both occurrences casts of that same weight before calling `omega`. The resulting inequalities reduce to comparing the high base-4 chunk with 2.
- Pack a static word in one traversal by maintaining the previously packed bits and incoming carry. Appending a two-bit word yields width `2 + 2*n`, so cast it to `2*(n+1)` at the boundary. Slice proofs simplify with `BitVec.extractLsb'_cast`, `BitVec.extractLsb'_append_eq_left` for the newest chunk, and `BitVec.extractLsb'_append_eq_of_add_le` for an earlier chunk. Lean reserves `prefix` as a keyword, so use `previous` for a local name.
- The width-parametric weighted-sum proofs use the ordinary Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The packed slice theorem uses `propext` and `Quot.sound`. Regression probes cover the legitimate `mu = 4` static transition and a carry beyond two 32-bit operands.
- **Assemble an arbitrary number of rows.** A round only recurses on the tail following a triple. Its length decreases by at least one on a list of three or more rows. The resulting well-founded reducer uses the same length proof for its correctness induction. Move the compressor equation into `BitVec.ofNat` to reason modulo the output width, then reuse the ripple-adder low word for the final two rows.
- **Select signed multiples by constructor.** Lean can reduce pattern matching on `Int.ofNat` and `Int.negSucc` directly. Prove the magnitude table for five entries and lift it with `BitVec.ofInt_neg` instead of normalizing both `natAbs` and a sign conditional separately for every signed digit.

# Lean observations from the corrected multiplication arrays

- Figures 9.4 and 9.5 have the same correction arithmetic. If the radix is `2^step` and the payload bias is `2^(w+extra)`, the first row's correction is one radix times the bias minus one bias times the negative flag. In a later row it is one less radix times the bias minus one bias times the flag, all at the digit weight. Combine the extra payload bit and step choices by parameters in the private theorem. The public radix-4 and radix-8 definitions instantiate those parameters.
- Keep raw unsigned row values in `Nat`, then cast to `Int` to show that the weighted flags cancel and the bias telescopes to one output period. `Int.natCast_sub` requires explicit bounds for each field, including the complement calculation from `BitVec.toNat_not`. To convert the final equality back to naturals, use `change` to cast the full right side as a single natural, then `Int.ofNat_inj.mp`. Taking `Nat.mod` drops the bias directly.
- For the signed magnitude multiple, use `BitVec.msb_eq_true_iff_two_mul_ge` and its false counterpart to distinguish whether truncating `2 * x.toNat` subtracts one period. Case split with `cases sign : x.msb` rather than asking simplification to infer the opposite Boolean equality. Normalize both occurrences of the power of two to an explicit cast of one `Nat` variable for `omega`.
- The signed array needs one final row even though the unsigned arrays absorb the bias into their low row. The signed correction row contains the otherwise missing always-set bias bit and the last digit's completion flag. At a width of `w + 1 + 2*(n+1)`, converting the sum through `BitVec.ofInt_add` drops the single output period.
- The 9.2 radix-4 and 9.5 radix-8 payloads here compute magnitude selection by taking the low bits of `x.toNat * digit.natAbs`. This expresses the book's narrow partial-product quantity directly. The separate compressor datapath has the shift/add multiplexer implementation, whose selected-multiple theorem can justify a future reuse of that implementation for the narrow payload.

## Zero anticipation and counting

- The CLZ tree returns a Boolean zero detector and a `BitVec d` count at depth $d$. Construct the parent count with `BitVec.cons`; its high bit is the upper child's zero flag. The count for an all-zero segment does not fit its width. The nonzero contract `count + value.log2 + 1 = width` avoids truncated subtraction. Use `Nat.log2_eq_iff` and `Nat.div_lt_iff_lt_mul` to move bounds through a split or right padding.
- The carry-in trailing-zero predictor follows from one use of `compress3_correct` on `x`, `y`, and their XOR. The parity word is zero and the majority word is OR. After the identity is projected to the low slice, `BitVec.xor_eq_zero_iff` and `BitVec.self_eq_add_left` give the zero-prefix criterion at any width.
- For known order, write $A$ for the complement of propagate and $K$ for kill. The low result including carry one is $D=A-2K$. The predictor is $A$ XOR $2K$. Its highest one marks the highest mismatching column $j$. Prove that $A$'s bit there is one by dividing both operands by $2^j$. The quotients differ by one and their halves agree. Inclusion of each kill bit in $A$ bounds cancellation: if $j>0$ then $2^{j-1}<D<2^{j+1}$. This simultaneously bounds the exponents of $D$ and $D-1$.
- For unknown order, rewrite the triple-column circuit using the two ordered marker words $U,V$ for the inputs and their complements. Its bit $j$ is $(U_j\lor U_{j+1})\land(V_j\lor V_{j+1})$. The identity $U$ XOR $V=2A$ shows $V_{j+1}=1$ at $U$'s highest mismatch whenever this bit lies below the top column. Thus the symmetrized predictor retains the same leading index. Complementing both operands exchanges generate and kill and covers the other order. This proof uses the printed circuit as defined and checks all three exceptional sums.
- Concrete checks cover every input word through eight bits for the tree, every pair of operands through five bits for the anticipators and both carry inputs and every low slice for the trailing-zero test. The 32- and 64-bit examples run through the same definitions. Both general LZA contracts use only `propext`, `Classical.choice`, and `Quot.sound`.

## Circuit diagrams and gate evaluation

- **Display checked visual assets offline.** Narrative figure references resolve only to named local PNGs. The renderer embeds them as data URLs and still treats arbitrary image tags as inert text. The optional Graphviz script checks that every displayed prefix join combines adjacent intervals and that the last level covers every prefix.
- **Preserve the tutorial in source.** Keep the explanation, alternate text, and trace of each small circuit in the corresponding Lean narrative. The diagram generator handles geometry, and the chapter manifest orders the text and the evaluator proofs.

## Lean observations from the circuit representations

- A circuit expression separates wiring from input values. `Gate.eval` assigns Boolean values, and the width-indexed circuit records the actual output positions. The proofs compare evaluations at symbolic width against the earlier adder implementations. The two output buses of a carry-save compressor compare through `BitVec.eq_of_getLsbD_eq_iff` and the library's per-bit rules for vector AND, OR, and XOR.
- Use the factored full-adder carry from Figure 8.3, `g || (p && cin)`, with `g = a && b` and `p = a XOR b`. The eight input assignments show that it agrees with the majority form. The factored carry has one occurrence of the incoming carry wire, which avoids duplicating a whole ripple chain inside another carry wire. The expression interpreter still evaluates shared subexpressions each time they are reached.
- Expose the per-bit consequence of `addFromPrefixes` once, using `BitVec.getLsbD_cons` on the private bus assembly. A prefix circuit then needs only to show that evaluating each generate/propagate expression produces the corresponding Boolean pair. The four network proofs split on the same stage decisions as their existing implementations. Keep `simp only` in those steps; unrestricted `simp` can change a symbolic zero word from `0` to `0#w` and keep a matching induction hypothesis from firing.
- Give the gate evaluator the explicit name `Bool.xor` for its Boolean operation. Inside `Gate.eval`, bare `xor` resolved to the gate constructor. Expose the previously private aligned-span helper with its positivity theorem so the Brent–Kung and Han–Carlson circuit distributions can reuse the same indices and decreasing measures.
- The graph extractor assigns wire numbers bottom-up and reuses identical flat nodes by matching the opcode and child wire numbers. The shared evaluator visits each node once. To prove `sharedNetlist_eval`, maintain that smaller indices supply every node's operands and that appending a node preserves the previous evaluated prefix. Use `Array.foldl_push` for the new node and `Array.foldl_induction` to prove the evaluator produces one Boolean per node. Reusing the result of `findIdx?` requires the indexed node equality, obtained by searching with `decide` and applying `Array.findIdx?_eq_some_iff_getElem`. The tests also compare graph and expression evaluation on all widths up to four in the circuit regressions, with exhaustive graph checks at width four.
- Lean 4.36.0 reports only `propext` for the full-adder circuit equivalence and `propext` plus `Quot.sound` for the word-level circuit equivalences.
- **Reuse the compressor for word-level half adders.** Specialize the weighted sum theorem to a zero third word. Simplification removes the zero XOR and every AND with zero, leaving the propagate and generate words without repeating the width induction.
