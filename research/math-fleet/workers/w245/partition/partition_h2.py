"""Build a Boolean partition of the exact registered Erdős 107 H2 and its W116 case files."""
from argparse import ArgumentParser
from hashlib import sha1
from itertools import product
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
PARENT = "fed3527ea7c3182327813dc1d80cbc78b6fcfbeb"
PINS = ((6,7,8,True), (7,8,9,False), (6,7,9,False), (6,8,9,False),
        (4,5,6,True), (8,10,11,True), (11,12,13,False))


def blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def validate_parent(path):
    raw = path.read_bytes()
    if blob(raw) != PARENT:
        raise ValueError("unexpected registered parent identity")
    statement = raw.decode().split("def H2 : Prop :=", 1)[1].split("/-- Branch", 1)[0].strip()
    units = tuple((int(a), int(b), int(c), t == "true") for a,b,c,t in
                  re.findall(r"g (\d+) (\d+) (\d+) = (true|false)", statement))
    assert units == PINS and statement.endswith("joined 4 4 ∨ joined 5 3")
    base = json.loads((HERE/"H2.json").read_text())
    assert tuple((*a["points"],a["sign"]) for a in base["anchors"]) == PINS
    return base, statement


def split_cases(parent, output, pivots):
    base, statement = validate_parent(parent)
    if len(pivots) not in (1, 2) or len(set(pivots)) != len(pivots):
        raise ValueError("supply one or two distinct pivot triples for two or four children")
    if any(not (len(t) == 3 and 0 <= t[0] < t[1] < t[2] < 16) or t in [a[:3] for a in PINS] for t in pivots):
        raise ValueError("each pivot must be a new strictly increasing triple")
    red = base["problem"] + ".R1"
    ns = "OMA.R_" + red.replace(".", "_")
    path = output / "reductions" / (red + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    cases_path = output/"cases"
    cases_path.mkdir(parents=True, exist_ok=True)
    lines = ["import " + base["module"], "import Mathlib.Data.Finset.Card", "import Mathlib.Order.Fin.Basic", "",
             "/-! The seven fixed signs and the joined-chain conclusion are from @paulogeyer’s reduction, PR #168722.",
             "This reduction splits the remaining orientations by exhaustive Boolean cases. -/", "", "namespace " + ns, ""]
    hyps = []
    for i, signs in enumerate(product((False,True), repeat=len(pivots)), 1):
        cfg = json.loads(json.dumps(base))
        key = "H" + str(i)
        cfg.update(problem=red+"."+key, target=ns+"."+key, module="OMAReductions."+ns.split(".")[1],
                   namespace=base["namespace"]+"Sub"+str(i))
        terms = [f"g {a} {b} {c} = {str(sign).lower()}" for (a,b,c),sign in zip(pivots,signs)]
        cfg["branch_description"] = "This branch adds the orientations " + ", ".join(terms) + "."
        cfg["adapter_lines"] = [base["adapter_lines"][0] + " " + " ".join(f"hcut{j}" for j in range(len(pivots)))]
        cfg["anchors"].extend(dict(points=list(t),sign=s,witness=f"hcut{j}") for j,(t,s) in enumerate(zip(pivots,signs)))
        (cases_path/(key+".json")).write_text(json.dumps(cfg,indent=2)+"\n")
        extra = "".join("  "+t+" →\n" for t in terms)
        lines += ["def "+key+" : Prop :=", "  "+statement.replace("  joined 4 4 ∨ joined 5 3",extra+"  joined 4 4 ∨ joined 5 3"), ""]
        hyps.append(key)
    lines += ["theorem main : "+" → ".join(hyps+[base["target"]])+" := by",
              "  intro "+" ".join("h"+str(i) for i in range(1,len(hyps)+1))+" g",
              "  dsimp only", "  intro hp ht5 hf5 hf6 hbase hbranch",
              "  "+" <;> ".join(f"cases hcut{j} : g {a} {b} {c}" for j,(a,b,c) in enumerate(pivots))]
    args = " ".join("hcut"+str(j) for j in range(len(pivots)))
    lines += [f"  · exact h{i} g hp ht5 hf5 hf6 hbase hbranch {args}" for i in range(1,len(hyps)+1)]
    lines += ["","end "+ns,""]
    path.write_text("\n".join(lines))
    return path


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("parent", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("pivots", nargs="*", default=["10,11,12","13,14,15"])
    a = p.parse_args()
    print(split_cases(a.parent, a.output, [tuple(map(int,t.split(","))) for t in a.pivots]))
