"""Translate the two odd-index searches to packing certificates on the full interval."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "search"))
from parity import bits, linear_progressions
from verify_fiber import derive, replay

FULL = (1 << 45) - 1
EXTREMIZERS = (31804531573431, 32608170874599)


def indices(word):
    return [i for i in range(45) if word >> i & 1]


def convert(even):
    lookup = {}
    for row in sorted(linear_progressions(90)):
        evens = bits([i//2 for i in row if i % 2 == 0])
        if evens & ~even:
            continue
        odds = bits([i//2 for i in row if i % 2])
        assert odds
        lookup.setdefault(odds, (row[0], row[1]-row[0]))
    forbidden = tuple(sorted(lookup))
    tree = derive(forbidden, 15)
    assert replay(tree, forbidden, 15) == len(tree)
    incoming = iter(tree)

    def step(yes, dropped):
        term = next(incoming)
        if term[0] == "split":
            _, i, units = term
            return ["s", 2*i+1, step(yes | (1 << i), dropped | units), step(yes, dropped | units)]
        representatives = {f & ~yes: lookup[f] for f in forbidden}
        if term[0] == "conflict":
            return ["c", *representatives[0]]
        _, units, disjoint = term
        residual = [1 << i for i in indices(dropped | units)] + disjoint
        return ["p", [representatives[r] for r in residual]]

    result = step(0, 0)
    assert next(incoming, None) is None
    return result


def audit(term, yes, no, counts):
    if term[0] == "s":
        _, i, on, off = term
        assert 0 <= i < 90 and i not in yes + no
        counts["splits"] += 1
        audit(on, [i] + yes, no, counts)
        audit(off, yes, [i] + no, counts)
        return
    if term[0] == "c":
        _, a, d = term
        assert d > 0 and a >= 0 and a+3*d < 90 and all(a+j*d in yes for j in range(4))
        counts["conflicts"] += 1
        return
    rows = term[1]
    omitted = list(no)
    for a, d in rows:
        assert d > 0 and a >= 0 and a+3*d < 90
        residual = [a+j*d for j in range(4) if a+j*d not in yes]
        assert residual
        omitted.extend(residual)
    assert 90 <= 39 + len(no) + len(rows)
    assert len(set(omitted)) == len(omitted)
    counts["packing_leaves"] += 1
    counts["progression_rows"] += len(rows)


def expr(term):
    if term[0] == "c":
        return f"(.conflict {term[1]} {term[2]})"
    if term[0] == "p":
        rows = ", ".join(f"({a},{d})" for a,d in term[1])
        return f"(.packing [{rows}])"
    _,i,on,off = term
    return f"(.split {i} {expr(on)} {expr(off)})"


def source(imports, namespace, body):
    header = "\n".join("import " + name for name in imports)
    options = "set_option maxRecDepth 32768\nset_option maxHeartbeats 0"
    return f"{header}\n\nnamespace {namespace}\n\nopen FourTermInterval\nopen Erdos142Interval90.Fibers\n{options}\n\n" + "\n\n".join(body) + f"\n\nend {namespace}\n"


def render(number, even, dest):
    yes = [2*i for i in indices(even)]
    no = [2*i for i in indices(FULL ^ even)]
    tree = convert(even)
    counts = Counter()
    audit(tree, yes, no, counts)
    family = f"ParityExtreme{number}"
    ns = "Erdos142Interval90.Fibers." + family
    modules = []
    joins = []

    def leaves(term):
        return leaves(term[2]) + leaves(term[3]) if term[0] == "s" else 1

    def block(t, selected, excluded):
        if leaves(t) <= 12:
            n = len(modules)
            name = f"{family}Block{n:03d}"
            modules.append(name)
            body = [f"private def certificate : Packing.Certificate := {expr(t)}",
                    f"theorem block{n} : Bound {selected} {excluded} := packed certificate (by decide +kernel)"]
            (dest / (name + ".lean")).write_text(source(["FiberBound"], ns, body))
            return f"block{n}"
        _, i, on, off = t
        a = block(on, [i] + selected, excluded)
        b = block(off, selected, [i] + excluded)
        name = f"join{len(joins)}"
        joins.append(f"private theorem {name} : Bound {selected} {excluded} := split_bound {i} (by decide) {a} {b}")
        return name

    name = block(tree, yes, no)
    joins += [f"theorem upper {{s : Nat → Bool}} (h : Free s 90) "
              f"(hm : Extrema.mask (fun i => s (2*i)) 0 45 = {even}) : count s 0 90 ≤ 39 :=\n"
              f"  from_indices h hm {name}", "#print axioms upper"]
    (dest / (family + ".lean")).write_text(source(modules, ns, joins))
    return {"even_mask": even, "maximum_total": 39, **counts, "blocks": len(modules),
            "modules": modules + [family]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    report = [render(i, m, args.directory) for i,m in enumerate(EXTREMIZERS)]
    hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(args.directory.glob("*.lean"))}
    print(json.dumps({"cases": report, "sources": hashes}, indent=2))


if __name__ == "__main__":
    main()
