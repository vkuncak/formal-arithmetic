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
