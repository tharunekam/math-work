"""Generate small independently kernel-reduced claims and their composition."""

from __future__ import annotations
import argparse
from dataclasses import dataclass
from pathlib import Path


@dataclass
class Node:
    n: int
    selected: tuple[int, ...]
    mask: int
    sums: int
    repeats: int
    odd: int
    added: Node | None = None
    skipped: Node | None = None
    count: int = 1


def make(n=0, selected=(), mask=0, sums=0, repeats=0, odd=0) -> Node:
    root = Node(n, selected, mask, sums, repeats, odd)
    if repeats > 22 or odd > 5:
        return root
    assert n < 62, "a surviving selection would invalidate the certificate"
    hits = [n+a for a in selected if (sums >> (n+a)) & 1]
    root.added = make(n + 1, (n,) + selected, mask | (1 << n),
                      sums | (mask << n) | (1 << (2*n)), repeats + len(hits),
                      odd + sum(h % 2 for h in hits))
    root.count += root.added.count
    if (sums >> n) & 1:
        root.skipped = make(n + 1, selected, mask, sums, repeats, odd)
        root.count += root.skipped.count
    return root


def generate(out: Path, leaf_max: int) -> None:
    out.mkdir(exist_ok=True)
    heads = []
    provider = {}
    leaves = []
    merges = []

    def visit(node: Node) -> str:
        name = f"cut{node.n}_{node.mask}"
        state = (f"⟨{list(node.selected)}, {node.mask}, {node.sums}, "
                 f"{node.repeats}, {node.odd}⟩")
        header = f"theorem {name} : feasible {62-node.n} {node.n} {state} = false := "
        if node.count <= leaf_max:
            leaves.append((name, header + "by decide", node.count))
        else:
            inc = visit(node.added)
            skip = "Or.inr " + visit(node.skipped) if node.skipped else "Or.inl (by decide)"
            children = [inc] + ([skip.split()[-1]] if node.skipped else [])
            merges.append((name, header + f"closeJoin (fuel := {61-node.n}) (n := {node.n}) (p := {state}) {inc} ({skip})", children))
        return name

    root = make()
    assert root.count == 168684
    top = visit(root)
    settings = "set_option maxRecDepth 30000\nset_option maxHeartbeats 0"
    def emit(name: str, imports: list[str], claims: list[str]) -> None:
        body = ["module", *["public import " + i for i in imports], "",
                "@[expose] public section", "namespace Erdos28.PrefixCutoff",
                settings, "", *claims, "", "end Erdos28.PrefixCutoff", ""]
        (out / (name + ".lean")).write_text("\n".join(body))
    group = []
    symbols = []
    work = 0
    for symbol,claim,size in leaves:
        group.append(claim)
        symbols.append(symbol)
        work += size
        if work >= 2800:
            name = f"PrefixLeaf{len(heads):03}"
            emit(name, ["PrefixJoin"], group)
            heads.append(name)
            for symbol in symbols: provider[symbol] = name
            group, symbols, work = [], [], 0
    if group:
        name = f"PrefixLeaf{len(heads):03}"
        emit(name, ["PrefixJoin"], group)
        heads.append(name)
        for symbol in symbols: provider[symbol] = name
    for start in range(0, len(merges), 140):
        chunk = merges[start:start + 140]
        name = f"PrefixMerge{start//140:03}"
        deps = set()
        claims = []
        for symbol,claim,children in chunk:
            for child in children:
                if provider[child] != name: deps.add(provider[child])
            provider[symbol] = name
            claims.append(claim)
        emit(name, sorted(deps), claims)
    emit("PrefixClosed", [provider[top]],
         [f"theorem cutoff26_closed : feasible 62 0 empty = false := {top}",
          "#print axioms cutoff26_closed"])
    print(f"{len(leaves)} directly reduced leaves, {len(merges)} merges, "
          f"{len(heads)} independent modules")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("generated"))
    parser.add_argument("--leaf-max", type=int, default=96)
    args = parser.parse_args()
    generate(args.out, args.leaf_max)
