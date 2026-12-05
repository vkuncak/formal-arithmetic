# Contributing proofs and reader chapters

A change to an algorithm has three audiences. Someone using the result needs its arithmetic contract. Someone reading the chapter needs to see why the hardware can meet that contract. Someone changing the proof needs to know which representation and Lean lemmas made it tractable. The public theorem, the prose in its Lean module, and the proof notes serve those purposes. [Chapter reader](../book/html/index.html) · [Lean proof notes](lean-notes.md) · [Circuit models](circuit-models.md)

## State the contract

Use `BitVec w` for a word and `Bool` for a flag. Choose the interpretation at the boundary of the algorithm. An unsigned slice has a starting bit and a length. A signed fixed-point word also needs a binary point, which can lie outside the stored bits. An integer model of a word operation must explain when reduction modulo $2^w$ gives the answer and when the mathematical result fits exactly. [Bit-vector definitions and examples](../book/html/Chapter02.html)

For a floating-point result, use exact `Rat` arithmetic for the reference. Integer powers of two express negative as well as positive exponents. Keep the sign of zero, exceptional classes, NaN payloads, and flags in the encoded interface. The sign bit of a rounded zero cannot be reconstructed from its rational value. A theorem about a numerical result and a theorem that an instruction writes the corresponding encoded word can have different hypotheses. [Format and encoding](../book/html/Chapter05.html) · [Instruction example](../book/html/Chapter12.html)

Prefer statements that quantify over word widths and iteration counts wherever the algorithm permits it. A carry proof starts with one column and composes at adjacent boundaries. A digit-recurrence proof records both the exact value represented by the state and a bound on its error. A hardware table or refinement schedule may apply only at particular widths. State these parameters and check each table on its own domain. For large finite certificates, checking endpoint inequalities per row can be much cheaper than enumerating all complete inputs. [Selector tables](../book/html/Chapter10.html) · [Reciprocal seed certificate](../book/html/Chapter11.html)

Small counterexamples belong beside the affected proof. For Lemma 8.6, the printed final term of the carry is `v & v`. On input `(0,1,0)` it alone would produce a carry. Figure 8.3 and the preceding identity use `v & w`, which agrees with the full-adder truth table. Similarly, Lemma 11.7 introduces `y1` but prints a bound involving `y3`. The single-precision proof checks the bound for the value actually consumed by the algorithm on the seven exceptional inputs. Record the source location, the decisive example or inequality, and the interpretation used in Lean. [Full adder](../FormalArithmetic/Add/Ripple.lean) · [Exceptional quotient inputs](../FormalArithmetic/Div/SingleCorrect.lean)

## Write the explanation where Lean checks the algorithm

Place the tutorial in `/-! … -/` comments in the module. Open a paragraph with the numerical question or the design constraint that motivates the next step. For example, two carry-save output words can each fit in four bits while their represented total needs five. Show which word has weight two before introducing the compressor invariant. A small worked input, a boundary case, or an SVG can give the reader a way to predict the answer before opening the Lean proof. [Carry-save example](../FormalArithmetic/Add/CarrySave.lean)

Use `/-- … -/` on declarations. The arithmetic chapters use **Source**, **Definition** or **Statement**, **Rationale** or **Proof**, and **Formalization** fields. Give the book section, figure or lemma and say which result follows under which hypotheses. Use a qualified Lean name in backticks when a short name is ambiguous. Keep enough of the contract and example in the narrative to let someone read the chapter with the declarations folded. Annotate external reading with the question it helps answer, and link a freely readable copy alongside a publication DOI when available. [Annotated Lean module](../FormalArithmetic/Add/Ripple.lean)

A chapter manifest orders its modules. The coverage ledger links algorithms to checked declarations. Update the affected entries when the proof interface or its scope changes. Keep established public contracts and regression examples available when introducing a new implementation, and expose the refinement as a named theorem. Record newly discovered proof techniques, expensive reductions, and representation choices with the smallest example that explains them. [Example manifest](../book/chapter08.json) · [Coverage ledger](../book/progress.json) · [Lean proof notes](lean-notes.md)

Use a local SVG for a diagram. Store it in `book/figures/` and refer to its stem in the narrative, for example `![One adder column with separate sum and carry outputs](reader-figure:full-adder)`. The renderer embeds the image so the page works offline. For a change to an adder layout, install Graphviz and run `python3 -I -S scripts/build_adder_figures.py` before regenerating the reader. [Adder drawings](../book/figures/) · [Figure generator](../scripts/build_adder_figures.py)

## Verify and publish a checkpoint

From a checkout with Elan and Python 3.10 or later, run the same build and reader checks used in CI.

```sh
bash scripts/verify.sh
python3 -B -I -S -m unittest discover -s scripts -p 'test_*.py'
python3 -I -S scripts/checkpoint_reader.py
python3 -I -S scripts/checkpoint_reader.py --check
```

The verifier builds the library and its regression root with the pinned Lean toolchain and bundled libraries. It explicitly runs the compiled declaration audit even on a warm build, then records the source hashes and transitive axiom dependencies in `verification/overall-audit-report.json`. The audit permits `propext`, `Classical.choice`, and `Quot.sound`. To investigate a failed audit, inspect the declaration's dependencies with `#print axioms` and check its helpers. The pinned toolchain's SAT-based bit-vector tactic can introduce a native evaluation dependency through certificate checking. For a small finite goal, `decide +kernel` can supply a kernel-checked proof. [Verifier](../scripts/verify.sh) · [Compiled audit](../FormalArithmetic/Audit.lean) · [Toolchain observations](lean-notes.md#toolchain-and-audit)

The checkpoint command updates the tracked pages in `book/html/`. With `--check` it compares the snapshot with a fresh render and reports missing, stale, or extra pages. To inspect a separate build, `python3 -I -S scripts/render_chapters.py` writes `build/reader/index.html`. Open the changed chapters from disk to check their mathematics, examples and figures. [Reader scripts](../scripts/render_chapters.py)

Start from the current `origin/main`. Name the branch with the next three-digit sequence number, a hyphen, and a short description. Commit the regenerated HTML alongside its sources and open a pull request against `main`. After CI passes, squash-merge the checkpoint to keep the main history linear. CI uploads both the audit and the offline reader. The main-branch deployment job can publish the same HTML when the repository's Pages source is set to GitHub Actions. [CI workflow](../.github/workflows/textbook.yml)
