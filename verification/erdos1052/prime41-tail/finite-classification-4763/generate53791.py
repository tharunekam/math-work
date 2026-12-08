"""Generate and cross-check the finite 53791 Lean data from the existing exact verifier."""
import argparse
from dataclasses import dataclass, field
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path
import runpy
import sys
import json

SCALE = 10**18
CUTOFF = 10**12
REPORT = 10**9
KNOWN = (3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191)


@dataclass
class Node:
    required: int
    available: int
    numerator: int
    denominator: int
    children: list = field(default_factory=list)
    kind: str = ""
    split: int = -1
    row: int = -1
    upper: int = -1


def old_replay(source, raw):
    """Record the actual original verifier's calls, without modifying its source."""
    api = runpy.run_path(str(source))
    primes = api["validate_catalogue"](raw)
    nodes, parents, tables = [], [], {}
    previous_profile = sys.getprofile()

    def profile(frame, event, result):
        if frame.f_code.co_filename != str(source):
            return
        name = frame.f_code.co_name
        if name == "visit":
            if event == "call":
                v = frame.f_locals
                node = Node(*(v[k] for k in ("included", "available", "numerator", "denominator")))
                if parents:
                    parents[-1].children.append(node)
                parents.append(node)
                nodes.append(node)
            elif event == "return":
                parents.pop()
        elif name == "classify" and event == "return":
            fields = ("children", "closure", "descendants", "rivals", "impossible", "conflicts_if_included",
                      "chosen", "blocked", "initial", "low", "pure_tail", "weights")
            tables.update({k: frame.f_locals[k] for k in fields})

    try:
        sys.setprofile(profile)
        receipt = api["classify"](primes)
    finally:
        sys.setprofile(previous_profile)
    assert len(nodes) == receipt["counts"]["visited"] == 139 and not parents
    return primes, nodes, tables, receipt


def verify(primes, nodes, tab, receipt):
    """Rebuild every recorded mask directly as a set of prime values."""
    allp = frozenset(primes)
    index = {p: i for i, p in enumerate(primes)}

    def frommask(mask):
        assert mask < 1 << len(primes)
        return frozenset(p for i, p in enumerate(primes) if mask & 1 << i)

    def mask(ps):
        return sum(1 << index[p] for p in ps)

    direct = {}
    for p in primes:
        x = p+1
        for t in (2, 41):
            while x % t == 0:
                x //= t
        ordinary = frozenset(t for t in primes if t <= p and x % t == 0)
        assert prod(ordinary) == x and p not in ordinary
        direct[p] = ordinary

    @cache
    def closure(p):
        return frozenset({p}).union(*(closure(t) for t in direct[p]))

    def conflict(s):
        used = {5}
        for p in s:
            if not used.isdisjoint(direct[p]):
                return True
            used.update(direct[p])
        return False

    known = frozenset(KNOWN)
    req_sets = [closure(p) for p in primes]
    removed_sets = [frozenset(q for q in primes if p in closure(q)) for p in primes]
    rivals = {p: frozenset(q for q in primes if q != p and direct[p] & direct[q]) for p in primes}

    def forbidden(s):
        bad = set().union(*(rivals[p] for p in s))
        return frozenset(q for q in primes if not closure(q).isdisjoint(bad))

    tabs = {
        "children": [mask(direct[p]) for p in primes],
        "closure": [mask(s) for s in req_sets],
        "descendants": [mask(s) for s in removed_sets],
        "rivals": [mask(rivals[p]) for p in primes],
        "conflicts_if_included": [mask(forbidden(known | s)) for s in req_sets],
        "impossible": mask(p for p in primes if conflict(known | closure(p))),
        "chosen": mask(known | closure(53791)), "initial": mask(known),
        "low": mask(p for p in primes if p <= REPORT),
        "weights": [(SCALE+p-2)//(p-1) for p in primes],
    }
    for name, observed in tabs.items():
        assert observed == tab[name], name
    common = known | {53791, *receipt["additional_forced"]}
    rows = [mask(common | set(r)) for r in receipt["residual_patterns"]]
    direct_root_block = (forbidden(frommask(tab["chosen"])) | frommask(tab["impossible"])
                         | removed_sets[index[41983]])
    assert mask(direct_root_block) == tab["blocked"]
    assert nodes[0].required == tab["chosen"]
    assert nodes[0].available == mask(allp - direct_root_block - frommask(nodes[0].required))
    cutoffs = []
    for node in nodes:
        contained = frommask(node.required)
        may = frommask(node.available)
        assert not (contained & may) and not conflict(contained)
        assert node.numerator == prod(p+1 for p in contained)
        assert node.denominator == prod(contained)
        tail = (Fraction(2*len(contained | may), CUTOFF-1) + tab["pure_tail"])*SCALE
        node.upper = sum(tab["weights"][index[p]] for p in may) - (-tail.numerator//tail.denominator)
        lo = SCALE * (1-Fraction(node.numerator, 2*node.denominator)*Fraction(2**64+1, 2**64)**2)
        if node.children:
            assert len(node.children) == 2 and node.numerator < 2*node.denominator
            assert node.upper >= lo.numerator//lo.denominator
            i = min(index[p] for p in may if p <= REPORT)
            node.kind, node.split = "split", i
            yes, no = node.children
            assert frommask(yes.required) == contained | req_sets[i]
            assert frommask(yes.available) == may - req_sets[i] - forbidden(known | req_sets[i])
            assert frommask(no.required) == contained
            assert frommask(no.available) == may - removed_sets[i]
        elif node.numerator >= 2*node.denominator:
            node.kind = "over"
        elif node.upper < lo.numerator//lo.denominator:
            node.kind = "short"
        else:
            assert all(p > REPORT for p in may)
            node.kind = "survive"
            node.row = rows.index(node.required & tab["low"])
            cutoffs.append(node.row)
    assert sorted(cutoffs) == list(range(9))
    assert [sum(n.kind==k for n in nodes) for k in ("split","over","short","survive")] == [69,18,43,9]
    return rows


def render_list(name, values, array=False):
    datatype = "Array Nat" if array else "List Nat"
    begin = "#[" if array else "["
    items = ",\n".join("  "+", ".join(str(x) for x in values[i:i+5]) for i in range(0, len(values), 5))
    return f"def {name} : {datatype} := {begin}\n{items}\n]\n"


def lean_tables(primes, tab, patterns):
    header = """import Init

/-! Catalogue-index masks for the repeated-41 branch containing 53791 and excluding 41983.
The bit at index i denotes the i-th prime in ascending order. -/
namespace Erdos1052.Support53791.Instance
"""
    parts = [header, render_list("primes", primes)]
    for name, key in (("base","initial"), ("initial","chosen"), ("blocked","blocked"),
                      ("impossible","impossible"), ("low","low")):
        parts.append(f"def {name} : Nat := {tab[key]}\n")
    parts.append(render_list("patterns", patterns))
    for name, key in (("direct","children"), ("need","closure"), ("down","descendants"),
                      ("rival","rivals"), ("ban","conflicts_if_included")):
        parts.append(render_list(name+"Rows", tab[key], array=True))
        parts.append(f"def {name} (i : Nat) : Nat := {name}Rows[i]?.getD 0\n")
    return "\n".join(parts) + "\nend Erdos1052.Support53791.Instance\n"


def lean_rules(primes, tab):
    def bits(m):
        return [i for i in range(len(primes)) if (m >> i) & 1]

    def fmt(row):
        if isinstance(row, tuple):
            return "("+", ".join(format(v) for v in row)+")"
        return str(row)

    def listing(row):
        return "["+", ".join(fmt(v) for v in row)+"]"

    parts = ["""import Support53791Tables

namespace Erdos1052.Support53791.Instance

/-! Sparse witnesses are decoded on demand from the already certified mask tables.
For a positive m, m XOR (m-1) consists of ones through its lowest set bit. -/
private def bitIndices : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, m =>
    if m = 0 then [] else
      (m ^^^ (m-1)).log2 :: bitIndices fuel (m &&& (m-1))

def kidIdx (i : Nat) : List Nat := bitIndices 305 (direct i)
def forceIdx (i : Nat) : List Nat := bitIndices 305 (need i)
def downIdx (i : Nat) : List Nat := bitIndices 305 (down i)

def rivalWitnesses (i : Nat) : List (Nat × Nat) :=
  (bitIndices 305 (rival i)).map fun j =>
    let overlap := direct i &&& direct j
    (j, (overlap ^^^ (overlap-1)).log2)

"""]
    bounds = []
    for row in tab["rivals"]:
        mask = 0
        for j in bits(row):
            mask |= tab["descendants"][j]
        bounds.append(mask)
    parts.append(render_list("rivalDownRows", bounds, array=True))
    parts.append("def rivalDown (i : Nat) : Nat := rivalDownRows[i]?.getD 0\n")
    for name,p in (("arm",53791),("absent",41983),("reserved",5)):
        parts.append(f"def {name} : Nat := {primes.index(p)}\n")
    parts.append("def baseIdx : List Nat := "+listing(bits(tab["initial"]))+"\n")
    for name in ("children","closure","descendants","rivals"):
        for m in tab[name]:
            decoded=[]
            x=m
            while x:
                decoded.append((x ^ (x-1)).bit_length()-1)
                x &= x-1
            assert decoded==bits(m)
    for i,rs in enumerate(tab["rivals"]):
        for j in bits(rs):
            overlap=tab["children"][i] & tab["children"][j]
            assert overlap and ((overlap ^ (overlap-1)).bit_length()-1)==bits(overlap)[0]
    witnesses=[]
    for i in bits(tab["impossible"]):
        group=bits(tab["initial"] | tab["closure"][i])
        seen={primes.index(5):None}
        hit=None
        for j in group:
            for k in bits(tab["children"][j]):
                if k in seen:
                    hit=(i, j if seen[k] is None else seen[k], j, k)
                    break
                seen[k]=j
            if hit is not None:
                break
        assert hit is not None
        witnesses.append(hit)
    parts.append("def impossibleWitnesses : List (Nat × Nat × Nat × Nat) := "+listing(witnesses)+"\n")
    return "\n".join(parts)+"\nend Erdos1052.Support53791.Instance\n"


def lean_tree(root):
    def render(node, indent):
        pref = " " * indent
        fields = f"{node.required} {node.required|node.available}"
        if node.kind != "split":
            return f"{pref}(.{('keep' if node.kind=='survive' else node.kind)} {fields})"
        yes, no = node.children
        return (f"{pref}(.split {fields} {node.split}\n" + render(yes,indent+2) + "\n"
                + render(no,indent+2) + ")")
    return """import Support53791Tree
import Support53791Tables

/-! The complete mask tree, with the inclusive upper mask at every node. -/
namespace Erdos1052.Support53791.Instance

def tree : Tree :=
""" + render(root, 2) + "\n\nend Erdos1052.Support53791.Instance\n"


def lean_checked(primes, masks, receipt):
    decoded = [[p for i,p in enumerate(primes) if (m >> i)&1] for m in masks]
    common=sorted(set.intersection(*(set(row) for row in decoded)))
    rows=",\n".join("  ["+", ".join(map(str,row))+"]" for row in decoded)
    return """import Support53791Data
import Support53791Prune

namespace Erdos1052.Support53791.Instance

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The whole annotated support tree passes the generic transition, bound and output checks. -/
theorem tree_checked : tree.check need ban down (gatesFor primes) low patterns = true := by
  decide +kernel

theorem tree_lo : tree.lo = initial := by decide +kernel

theorem tree_hi : tree.hi = ((2^primes.length-1) ^^^ blocked) := by decide +kernel

/-- The numerical meaning of the mask used when the search stops splitting. -/
theorem low_primes : smallPrimes primes low = primes.filter (· ≤ 1000000000) := by
  decide +kernel

/-- All nine low-prime lists, with the common and baseline entries included. -/
def physicalPatterns : List (List Nat) := [
""" + rows + """
]

theorem decoded_patterns : patterns.map (smallPrimes primes) = physicalPatterns := by
  decide +kernel

/-- Values common to every accepted mask. -/
def commonMask : Nat := patterns.foldl (fun x y => x &&& y) (2^primes.length-1)

theorem decoded_common : smallPrimes primes commonMask =
  [""" + ", ".join(map(str,common)) + """] := by
  decide +kernel

theorem additional_forced : (smallPrimes primes commonMask).filter
    (fun p => !([3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791] : List Nat).contains p) =
  [""" + ", ".join(map(str,receipt["additional_forced"])) + """] := by
  decide +kernel

/-- Every physical output row contains all nine additional forced divisors. -/
def forcedValues : List Nat := [""" + ", ".join(map(str,receipt["additional_forced"])) + """]

private theorem forcedCheck : patterns.all (fun m =>
    forcedValues.all (fun p => (smallPrimes primes m).contains p)) = true := by
  decide +kernel

theorem forced_in_row {m p : Nat} (hm : m ∈ patterns) (hp : p ∈ forcedValues) :
    p ∈ smallPrimes primes m := by
  have row := List.all_eq_true.mp forcedCheck m hm
  exact List.contains_iff_mem.mp (List.all_eq_true.mp row p hp)

end Erdos1052.Support53791.Instance
"""


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verifier",required=True,type=Path,help="path to verify53791.py")
    parser.add_argument("--catalogue",required=True,type=Path,help="path to source-certificate.json")
    parser.add_argument("--out-dir",required=True,type=Path)
    args=parser.parse_args()
    primes,nodes,tab,receipt=old_replay(args.verifier.resolve(),json.loads(args.catalogue.read_bytes()))
    patterns=verify(primes,nodes,tab,receipt)
    args.out_dir.mkdir(exist_ok=True, parents=True)
    (args.out_dir/"Support53791Tables.lean").write_text(lean_tables(primes,tab,patterns),encoding="utf-8")
    (args.out_dir/"Support53791RuleData.lean").write_text(lean_rules(primes,tab),encoding="utf-8")
    (args.out_dir/"Support53791Data.lean").write_text(lean_tree(nodes[0]),encoding="utf-8")
    (args.out_dir/"Support53791Checked.lean").write_text(lean_checked(primes,patterns,receipt),encoding="utf-8")
    print(json.dumps({"catalogue_count":len(primes),"counts":receipt["counts"],
                      "all_node_states_and_rule_masks_cross_checked":True,
                      "prime_indices":{p:primes.index(p) for p in (5,41983,53791)}},sort_keys=True))


if __name__ == "__main__":
    main()
