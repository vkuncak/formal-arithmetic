# Formal Arithmetic

An executable Lean 4 companion to the arithmetic algorithms in Chapters 1–11 of David M. Russinoff’s *Formal Verification of Floating-Point Hardware Design*, second edition. The Lean package uses the pinned toolchain and bundled libraries. [Monograph](https://doi.org/10.1007/978-3-030-87181-9) · [Formalization plan](docs/formalization-plan.md)

## Verify and read

From the repository root, with Elan and Python 3.10 or later available, run

```sh
bash scripts/verify.sh
python3 -I -S scripts/render_chapters.py
```

Open `build/reader/index.html` for chapter progress and the worked examples and proofs linked from completed items. The reader runs offline. In GitHub Actions, download and extract the `arithmetic-reader` artifact and open its `index.html`. Lean checks the library and regressions, and the renderer uses the declaration audit in `verification/overall-audit-report.json`.

## Milestones

Push numbered branches with descriptive names, starting with `001-ripple-carry-adder`. Update the progress index and the affected chapter pages together with the Lean implementation. Use module comments to introduce the mathematics and declaration docstrings to give the book citation, mathematical contract, and proof idea, as in Jech’s `Orders.lean`. Record proof difficulties, useful lemmas, and design decisions as they occur so the next contributor can pick up the work. [Reader source example](https://github.com/vkuncak/jech-formal/blob/d1e620e5f5ba43c73579f1689542a2fde6886944/Jech/Chapter02/Orders.lean) · [Lean development notes](docs/lean-notes.md)
