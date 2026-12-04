#!/usr/bin/env python3
"""Update or check the offline HTML snapshot in book/html."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from render_chapters import ROOT, render_all
from render_textbook import LEMMA_INDEX_PAGE, RenderError


def html_pages(directory: Path) -> dict[str, bytes]:
    return {path.relative_to(directory).as_posix(): path.read_bytes()
            for path in directory.rglob("*.html") if path.is_file()}


def checkpoint(root: Path, check: bool = False, generated_dir: Path | None = None) -> int:
    if generated_dir is None:
        with TemporaryDirectory(prefix="arithmetic-reader-") as temporary:
            output = Path(temporary)
            render_all(root / "book/progress.json", root / "verification/overall-audit-report.json",
                       output, root=root)
            generated = html_pages(output)
    else:
        generated = html_pages(generated_dir)
    required = {"index.html", LEMMA_INDEX_PAGE}
    if missing := required - generated.keys():
        raise RenderError("Generated reader is missing " + ", ".join(sorted(missing)))

    snapshot = root / "book/html"
    existing = html_pages(snapshot)
    added = generated.keys() - existing.keys()
    removed = existing.keys() - generated.keys()
    changed = {name for name in generated.keys() & existing.keys() if generated[name] != existing[name]}
    if check:
        differences = [
            f"{label} pages {', '.join(sorted(names))}"
            for label, names in (("missing", added), ("stale", changed), ("extra", removed)) if names
        ]
        if differences:
            raise RenderError("Reader snapshot differs (" + " | ".join(differences)
                              + "). Run python3 -I -S scripts/checkpoint_reader.py.")
        return len(generated)

    snapshot.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".reader-", dir=snapshot) as staging:
        for name in sorted(added | changed):
            page = Path(staging) / name
            page.parent.mkdir(parents=True, exist_ok=True)
            page.write_bytes(generated[name])
        for name in sorted(added | changed):
            destination = snapshot / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            (Path(staging) / name).replace(destination)
    for name in sorted(removed):
        (snapshot / name).unlink()
    return len(generated)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare the snapshot with a rendered reader")
    parser.add_argument("--generated-dir", type=Path, help="Reuse a rendered directory with --check")
    args = parser.parse_args(argv)
    if args.generated_dir is not None and not args.check:
        parser.error("--generated-dir requires --check")
    try:
        count = checkpoint(ROOT, args.check, args.generated_dir)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f"Reader checkpoint failed: {exc}", file=sys.stderr)
        return 1
    action = "Checked" if args.check else "Updated"
    print(f"{action} {count} HTML pages in book/html.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
