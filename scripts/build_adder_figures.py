#!/usr/bin/env python3
"""Rebuild the Chapter 8 SVGs with Graphviz dot and neato.

The chapter renderer embeds the checked images. A reader build needs only
Python and the existing renderer dependencies.
"""
from __future__ import annotations

import json
from pathlib import Path
import subprocess

FIGURES = Path(__file__).resolve().parents[1] / "book" / "figures"
GRAPH = """
graph [bgcolor="#f8fafc", pad=0.25, fontname="DejaVu Sans", fontsize=12];
node [shape=box, style="rounded,filled", color="#203b59", fillcolor="#ffffff",
      fontcolor="#102b49", fontname="DejaVu Sans", fontsize=12, margin="0.12,0.08"];
edge [color="#526c87", penwidth=1.3, arrowsize=0.7, fontname="DejaVu Sans", fontsize=11];
"""

HALF_ADDER = """
rankdir=TB;
{rank=same; x [label="x"]; y [label="y"];}
{rank=same; p [label="XOR", fillcolor="#d9eef2"]; g [label="AND", fillcolor="#d9eef2"];}
{rank=same; sum [label="sum  weight 1"]; carry [label="carry  weight 2"];}
x -> p; y -> p; x -> g; y -> g; p -> sum; g -> carry;
"""

FULL_ADDER = """
rankdir=TB;
{rank=same; x [label="x"]; y [label="y"]; cin [label="c in"];}
p [label="XOR", fillcolor="#d9eef2"]; g [label="AND", fillcolor="#d9eef2"];
{rank=same; p; g;}
t [label="AND", fillcolor="#d9eef2"]; sx [label="XOR", fillcolor="#d9eef2"];
{rank=same; t; sx;}
co [label="OR", fillcolor="#d9eef2"];
s [label="sum"]; cout [label="c out"];
{rank=same; s; cout;}
x -> p; y -> p; x -> g; y -> g;
p -> sx; cin -> sx; p -> t; cin -> t;
g -> co; t -> co; sx -> s; co -> cout;
"""

RIPPLE = """
rankdir=TB;
{rank=same; x0 [label="x[0]"]; y0 [label="y[0]"]; x1 [label="x[1]"]; y1 [label="y[1]"];}
{rank=same; cin [label="c in"]; f0 [label="FA 0", fillcolor="#d9eef2"];
 f1 [label="FA 1", fillcolor="#d9eef2"]; cout [label="c out"];}
{rank=same; s0 [label="s[0]"]; s1 [label="s[1]"];}
x0 -> f0; y0 -> f0; x1 -> f1; y1 -> f1;
cin -> f0 [color="#9a3412", penwidth=2];
f0 -> f1 [label=" c[1] ", color="#9a3412", fontcolor="#9a3412", penwidth=2];
f1 -> cout [color="#9a3412", penwidth=2];
f0 -> s0; f1 -> s1;
"""

CARRY_SAVE = """
rankdir=TB;
{rank=same; x0 [label="x[0]"]; y0 [label="y[0]"]; z0 [label="z[0]"];
 x1 [label="x[1]"]; y1 [label="y[1]"]; z1 [label="z[1]"];}
{rank=same; f0 [label="FA 0", fillcolor="#d9eef2"]; f1 [label="FA 1", fillcolor="#d9eef2"];}
{rank=same; s0 [label="s[0]  weight 1"]; c0 [label="c[0]  weight 2"];
 s1 [label="s[1]  weight 2"]; c1 [label="c[1]  weight 4"];}
x0 -> f0; y0 -> f0; z0 -> f0; x1 -> f1; y1 -> f1; z1 -> f1;
f0 -> s0; f0 -> c0 [color="#9a3412", penwidth=2];
f1 -> s1; f1 -> c1 [color="#9a3412", penwidth=2];
"""


def prefix_stages(network: str, depth: int, reductions: int = 0) -> list[tuple[str, list[int | None]]]:
    """The other operand in each column, or None for a pass-through."""
    columns = range(2**depth)
    row: list[tuple[str, list[int | None]]] = []
    if network in {"lookahead", "ladner-fischer"}:
        for d in range(depth):
            half = 2**d
            row.append((f"Join {2 * half}-bit blocks", [
                i - i % (2 * half) + half - 1 if i % (2 * half) >= half else None
                for i in columns
            ]))
    elif network == "kogge-stone":
        for d in range(depth):
            half = 2**d
            row.append((f"Join windows {half} apart", [i - half if i >= half else None for i in columns]))
    else:
        block_stages = depth if network == "brent-kung" else reductions
        for d in range(block_stages):
            half = 2**d
            row.append((f"Reduce {2 * half}-bit blocks", [
                i - half if (i + 1) % (2 * half) == 0 else None for i in columns
            ]))
        if network == "han-carlson":
            for d in range(block_stages, depth):
                half = 2**d
                row.append((f"Join endpoints {half} apart", [
                    i - half if (i + 1) % (2**block_stages) == 0 and i >= half else None for i in columns
                ]))
        for d in reversed(range(block_stages)):
            half = 2**d
            partners = [i - half if i >= half and (i + 1) % (2 * half) == half else None for i in columns]
            if any(partner is not None for partner in partners):
                row.append((f"Distribute across {half} bit{'s' if half > 1 else ''}", partners))
    return row


def check_prefix_layout(width: int, stages: list[tuple[str, list[int | None]]]) -> None:
    spans = [(i, i + 1) for i in range(width)]
    for label, partners in stages:
        updated = spans.copy()
        for column, partner in enumerate(partners):
            if partner is None:
                continue
            low, boundary = spans[partner]
            upper, high = spans[column]
            if boundary != upper:
                raise ValueError(f"{label} in column {column} joins nonadjacent blocks")
            updated[column] = (low, high)
        spans = updated
    if spans != [(0, i + 1) for i in range(width)]:
        raise ValueError("The last level must cover every prefix")


def prefix_graph(width: int, stages: list[tuple[str, list[int | None]]]) -> str:
    lines = ['node [fixedsize=true, width=0.29, height=0.29, shape=circle, margin=0];']
    for level, (label, partners) in enumerate([("Bit pairs", [None] * width), *stages]):
        y = -level * 44
        lines.append(f't{level} [shape=plaintext, fixedsize=true, width=2.75, '
                     f'pos="96,{y}!", label={json.dumps(label)}];')
        for column, partner in enumerate(partners):
            x = 208 + column * 49
            pos = f'pos="{x},{y}!"'
            if level == 0:
                lines.append(f'n{level}_{column} [{pos}, label="{column}", fillcolor="#d9eef2"];')
                continue
            fill = "#087177" if partner is not None else "#f8fafc"
            lines.append(f'n{level}_{column} [{pos}, label="", fillcolor="{fill}"];')
            lines.append(f'n{level-1}_{column} -> n{level}_{column};')
            if partner is not None:
                lines.append(f'n{level-1}_{partner} -> n{level}_{column} [color="#9a3412", penwidth=2];')
    return "\n".join(lines)


def write_svg(name: str, graph: str, layout: str = "dot") -> None:
    command = [layout, "-Tsvg"] if layout == "dot" else [layout, "-n2", "-Tsvg"]
    document = subprocess.run(command, input=f"digraph model {{\n{GRAPH}\n{graph}\n}}".encode(),
                         check=True, stdout=subprocess.PIPE).stdout
    root = document.index(b"<svg ")
    (FIGURES / f"{name}.svg").write_bytes(document[root:])


def main() -> None:
    FIGURES.mkdir(parents=True, exist_ok=True)
    write_svg("half-adder", HALF_ADDER)
    write_svg("full-adder", FULL_ADDER)
    write_svg("ripple-2", RIPPLE)
    write_svg("carry-save-2", CARRY_SAVE)
    for name, depth, reductions in [
        ("lookahead", 1, 0),
        ("ladner-fischer", 2, 0),
        ("kogge-stone", 2, 0),
        ("brent-kung", 2, 0),
        ("han-carlson", 3, 1),
    ]:
        width = 2**depth
        stages = prefix_stages(name, depth, reductions)
        check_prefix_layout(width, stages)
        write_svg(f"{name}-{width}", prefix_graph(width, stages), "neato")


if __name__ == "__main__":
    main()
