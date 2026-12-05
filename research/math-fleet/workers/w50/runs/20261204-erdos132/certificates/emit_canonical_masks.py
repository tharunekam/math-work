"""Build the 294 colour-normalized five-site filters and 111 ordinary Lean model checks."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path


def mask_record(base, original):
    palette = list(dict.fromkeys(base))
    if len(palette) < 3:
        raise ValueError("colour normalization needs at least three represented old colours")
    palette.extend(c for c in "0123" if c not in palette)
    norm = {int(c): i for i, c in enumerate(palette)}
    key = sum(norm[int(c)] << (2*i) for i,c in enumerate(base))
    mask = 0
    for row in range(1024):
        if original & (1 << row):
            new = sum(norm[(row >> (2*i)) & 3] << (2*i) for i in range(5))
            mask |= 1 << new
    return key, mask


def lookup(items, depth=0):
    if not items:
        return "none"
    if len(items) == 1:
        key, mask = items[0]
        rows = "[" + ", ".join(str(i) for i in range(1024) if (mask >> i) & 1) + "]"
        return f"if k = {key} then some {rows} else none"
    split = len(items)//2
    left, right = lookup(items[:split], depth+1), lookup(items[split:], depth+1)
    space = "\n" + "  "*(depth+2)
    return f"if k < {items[split][0]} then" + space + left + space + "else" + space + right


def model_blocks(code):
    """24 ordered completions per closed decision; all 720 are covered by join twice."""
    branches=[]
    test=f"(test table {code})"
    for first in range(6):
        for second in range(6):
            if first!=second:
                branches.append(f"private theorem step{first}{second} : orders {test} 4 [{second}, {first}] = true := by decide")
        terms=["(by decide)" if first==second else f"step{first}{second}" for second in range(6)]
        branches.extend([f"private theorem first{first} : orders {test} 5 [{first}] = true :=",
                         f"  CanonicalBlocks.join {test} 4 [{first}] " + " ".join(terms)])
    branches.extend([f"theorem checked : orders {test} 6 [] = true :=",
                     f"  CanonicalBlocks.join {test} 5 [] " + " ".join(f"first{i}" for i in range(6))])
    return "\n".join(branches)


def model_render(index, code):
    name = "CanonicalSix" + str(index)
    return f"""module
public import CanonicalTable
public import CanonicalBlocks
public import CoverageCatalogue
public section
namespace Erdos132.Coverage.{name}
open CanonicalRestriction CanonicalMasks CanonicalTable Catalogue
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem code_eq : codes ({index} : Id) = {code} := by decide
{model_blocks(code)}
theorem permits_of_placement (base row : List Colour)
    (placed : Placement (codes ({index} : Id)) base row) : permits table base row = true := by
  rw [code_eq] at placed
  exact placement_permits table {code} checked base row placed
end Erdos132.Coverage.{name}
#print axioms Erdos132.Coverage.{name}.checked
#print axioms Erdos132.Coverage.{name}.permits_of_placement
"""


def audit(models, table):
    edges = list(itertools.combinations(range(6), 2))
    base_edges = list(itertools.combinations(range(5), 2))
    orders = list(itertools.permutations(range(6)))
    observed = 0
    distinct = set()
    for index, digits in models:
        g = [[0]*6 for _ in range(6)]
        for (i,j), c in zip(edges, digits):
            g[i][j] = g[j][i] = int(c)
        for p in orders:
            raw = [g[p[a]][p[b]] for a,b in base_edges]
            pal = list(dict.fromkeys(raw))
            key = sum(pal.index(c) << (2*j) for j,c in enumerate(raw))
            if key not in table:
                continue
            row = sum((pal.index(c) if c in pal else len(pal)) << (2*j)
                      for j,c in enumerate(g[p[i]][p[5]] for i in range(5)))
            if not (table[key] >> row) & 1:
                raise ValueError(f"model {index} lost at order {p}")
            observed += 1
            distinct.add((key,row))
    return {"model_orders":len(models)*len(orders), "matched_placements":observed,
            "matched_base_groups":len({key for key, row in distinct}), "matched_distinct":len(distinct)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("models","certificate","out"):
        ap.add_argument(arg,type=Path)
    args = ap.parse_args()
    raw = json.loads(args.certificate.read_bytes())
    models = [(int(i),code) for i,kind,n,code in (line.split() for line in args.models.read_text().splitlines())
              if kind == "K" and n == "6"]
    if [i for i, _ in models] != list(range(5359,5470)):
        raise ValueError("unexpected retained interval")
    table = {}
    for base, mask in raw["filters"].items():
        key, encoded = mask_record(base, int(mask,16))
        if key in table and table[key] != encoded:
            raise ValueError("inconsistent normalized five-site masks")
        table[key] = encoded
    args.out.mkdir(exist_ok=True,parents=True)
    tablefile=args.out/"CanonicalTable.lean"
    tablefile.write_text("module\npublic import CanonicalMasks\npublic section\nnamespace Erdos132.Coverage.CanonicalTable\nopen CanonicalMasks\n@[expose] def table (k : Nat) : Option (List Nat) :=\n  "
                         +lookup(sorted(table.items()))+"\nend Erdos132.Coverage.CanonicalTable\n")
    receipt = audit(models, table)
    if receipt != {"model_orders":79920, "matched_placements":3335, "matched_base_groups":294, "matched_distinct":1764}:
        raise ValueError(receipt)
    for i,digits in models:
        code = sum(int(c) << (2*j) for j,c in enumerate(digits))
        (args.out/f"CanonicalSix{i}.lean").write_text(model_render(i,code))
    receipt["source_sha256"] = {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(args.out.glob("*.lean"))}
    (args.out/"generated.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print({k:v for k,v in receipt.items() if k!="source_sha256"},flush=True)


if __name__=="__main__":
    main()
