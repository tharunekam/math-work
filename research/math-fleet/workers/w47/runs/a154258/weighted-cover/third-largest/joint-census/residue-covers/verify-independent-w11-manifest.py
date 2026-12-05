"""Check coverage and integer inequalities of every independently generated W11 proof packet."""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
AUDITS = HERE / "independent-audits"

def read(path):
    return json.loads(path.read_text())

def exhaustive(rows, primes, prefix):
    tree = {}
    leaf_marker = "closed"
    for row in rows:
        fixed = {int(key):value for key,value in row["fixed"].items()}
        assert row["capacity"] < row["total"] and row["minSurvivors"] >= 1
        assert all(fixed.get(key) == value for key,value in prefix.items())
        node = tree
        depth = len(prefix)
        while depth < len(primes) and primes[depth] in fixed:
            value = fixed[primes[depth]]
            assert 0 <= value < primes[depth] and leaf_marker not in node
            node = node.setdefault(value,{})
            depth += 1
        assert len(fixed) == depth and not node
        node[leaf_marker] = True
    def complete(node, depth):
        if leaf_marker in node:
            assert node == {leaf_marker: True}
            return
        assert depth < len(primes) and set(node) == set(range(primes[depth]))
        for child in node.values():
            complete(child,depth+1)
    complete(tree,len(prefix))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--partial",action="store_true",help="report progress without requiring all sectors")
    args=parser.parse_args()
    models={**read(HERE/"weight11-compact-audit-models.json"),
            **read(HERE/"weight11-hard-sector-input.json")}
    found={}
    total_leaves=0
    for path in sorted(AUDITS.glob("*.json")):
        name=path.name
        if name.startswith("compact-"):
            packet=read(path)
            assert not packet["fail"]
            cases=packet["cases"]
        elif name.startswith("extended-"):
            cases=[read(path)]
        else:
            continue
        for case in cases:
            key=f"{case['p']}-{case['M']}"
            model=models[key]
            column_set=set(model["ps"])
            primes=[q for q in (3,5,7,11,13,17,19,23,29,31) if str(q) in column_set]
            first=case.get("first_residue")
            assert first is None or (primes[0]==3 and first in (0,1,2))
            prefix={} if first is None else {3:first}
            exhaustive(case["leaves"],primes,prefix)
            total_leaves+=len(case["leaves"])
            parts=found.setdefault(key,set())
            assert first not in parts
            parts.add(first)
    complete={k for k,parts in found.items() if parts=={None} or parts=={0,1,2}}
    pending=sorted(set(models)-complete)
    assert len(models)==202
    if not args.partial:
        assert not pending, pending
    print(json.dumps({"expected":len(models),"independently_complete":len(complete),
                      "leaves":total_leaves,"pending":pending}))

if __name__=="__main__":
    main()
