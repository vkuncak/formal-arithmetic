# Formal Arithmetic

An executable Lean 4 companion to David M. Russinoff’s *Formal Verification of Floating-Point Hardware Design*, second edition. The verified algorithms in Chapters 1–11 provide arithmetic specifications for the upcoming circuit models. The package uses the pinned Lean toolchain and its bundled libraries. [Monograph](https://doi.org/10.1007/978-3-030-87181-9) · [Chapters 1–11 plan](docs/formalization-plan.md)

Work on Chapters 12–22 starts with Chapter 15’s modeling language. Describe the combinational datapath first. When the source identifies registers, feedback, or work grouped into a cycle, model those boundaries and explain what can be observed there. [Datapath and circuit plan for Chapters 12–22](docs/sequential-circuit-plan.md)

## Verify and read

Open [`book/html/index.html`](book/html/index.html) in a browser from your checkout to read the committed checkpoint offline. The index tracks all 22 chapters and links to the available worked examples and audited correctness proofs.

From the repository root, with Elan and Python 3.10 or later available, run

```sh
bash scripts/verify.sh
python3 -I -S scripts/render_chapters.py
```

The command writes a fresh reader to `build/reader/index.html`. Lean checks the library and regressions, and the renderer uses the declaration audit in `verification/overall-audit-report.json`. GitHub Actions also builds the reader and uploads it as the `arithmetic-reader` artifact.

## GitHub Pages

After each push to `main`, CI deploys the verified HTML to GitHub Pages. Open the site from the **github-pages** environment link in the successful **Deploy reader to GitHub Pages** job. Pull requests and numbered branch pushes build the same Pages artifact for review. [Workflow runs](https://github.com/vkuncak/formal-arithmetic/actions/workflows/textbook.yml)

Set **Settings → Pages → Build and deployment → Source** to **GitHub Actions**. To redeploy the current checkpoint, select **Run workflow** on **Lean and textbook** and choose `main`. [Pages settings](https://github.com/vkuncak/formal-arithmetic/settings/pages)

## Checkpoints

After the previous checkpoint lands, fetch `origin` and branch from `origin/main`. Name the branch with the next three-digit number followed by a hyphen and a short description. Open the PR against `main` and squash-merge after CI passes.

Update the Lean implementation, chapter manifests, and `book/progress.json` together. Use module comments to introduce the mathematics and declaration docstrings to give the book citation, mathematical contract, and proof idea. Record proof difficulties, useful lemmas, and design decisions as they occur. [Reader source example](https://github.com/vkuncak/jech-formal/blob/d1e620e5f5ba43c73579f1689542a2fde6886944/Jech/Chapter02/Orders.lean) · [Lean development notes](docs/lean-notes.md)

Regenerate and commit the checkpoint HTML alongside those changes.

```sh
bash scripts/verify.sh
python3 -I -S scripts/checkpoint_reader.py
git add -- book/html
```

CI builds the HTML from the audited sources on pull requests, `main`, and numbered branch pushes. It compares the generated pages with `book/html/` and fails when a page is missing, extra, or stale. To run that comparison locally after verification, pass `--check` to `scripts/checkpoint_reader.py`.

## Chapter 8 diagrams

The reader embeds the checked SVGs in `book/figures/`. To rebuild them after changing the diagram layouts, install Graphviz and run `python3 -I -S scripts/build_adder_figures.py`, then regenerate the HTML. The normal reader build uses the committed images.

Use `![Descriptive alternate text](reader-figure:diagram-name)` in a Lean narrative comment to embed an SVG from that directory.
