# Formal Arithmetic

How does a circuit that sees only bits deliver a correctly rounded quotient? This Lean 4 companion to David M. Russinoff’s *Formal Verification of Floating-Point Hardware Design* connects exact arithmetic to the words and flags an instruction returns. It covers algorithms from all 22 chapters of the second edition and uses Lean’s bundled libraries, without Mathlib. [Source monograph](https://doi.org/10.1007/978-3-030-87181-9)

## Read the companion

Open `book/html/index.html` in a browser from a local checkout. All chapters, diagrams, and proofs are included and work offline. Each chapter lets you move from the explanation to the Lean definition or proof at the point where it matters. Use the lemma index to find a result by name, or search within a chapter for a phrase such as “carry chain”. [Chapter index](book/html/index.html) · [Lemma index](book/html/lemma-index.html)

You can start with a question that interests you.

- **What happens to a carry?** In a four-bit adder, `1111 + 0001` produces four zero bits and a carry worth sixteen. Chapter 8 shows how a ripple adder accounts for that carry one column at a time and how a parallel-prefix network can compute the same carries in a tree. The gate diagrams use small widths. The ripple proof works for any width. [Chapter 8](book/html/Chapter08.html) · [Ripple adder in Lean](FormalArithmetic/Add/Ripple.lean)
- **Which bits decide how to round?** An exact result can fall between two numbers a format can store. Chapter 6 shows how the first discarded bit and the presence of any later one distinguish a midpoint from its two sides. Chapter 7 uses a square comparison to settle the same question for a root. [Chapter 6](book/html/Chapter06.html) · [Chapter 7](book/html/Chapter07.html)
- **What does a proof about a circuit say?** Chapter 15 gives word-level expressions a meaning and proves that lowering them to a circuit preserves their values. Chapter 18 shows why it helps to observe registers at a clock edge. After setup, each iterative edge advances the divider by two radix-eight digits. A bound on the remainder explains how much of the quotient those digits determine. [Chapter 15](book/html/Chapter15.html) · [Chapter 18](book/html/Chapter18.html)

For a numerical introduction, David Goldberg’s tutorial explains why a small rounding error can become visible after subtraction. Its discussion of guard digits is a useful companion to the adder and rounding chapters. [Open tutorial](https://docs.oracle.com/cd/E19957-01/806-3568/ncg_goldberg.html) · [Article DOI](https://doi.org/10.1145/103162.103163)

## Check the proofs

With [Elan](https://lean-lang.org/install/) and Python 3.10 or later installed, run this command from the repository root.

```sh
bash scripts/verify.sh
```

The script builds with the toolchain in `lean-toolchain`, checks the axioms used by the public declarations, and writes its report to `verification/overall-audit-report.md`. To check the committed HTML against those same sources, run `python3 -I -S scripts/checkpoint_reader.py --check`.

The contributor guide explains how to add a theorem, write its reader commentary, and regenerate the HTML. The circuit guide describes what the models expose at their inputs, outputs, and clock edges. The Lean notes collect proof techniques and the design decisions behind them. [Contributing](docs/contributing.md) · [Circuit models](docs/circuit-models.md) · [Lean notes](docs/lean-notes.md)
