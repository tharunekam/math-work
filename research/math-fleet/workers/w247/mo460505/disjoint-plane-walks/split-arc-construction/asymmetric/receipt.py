"""Check a completed solver run on every prescribed subset and its literal leaves."""
import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("input", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("retained", type=int)
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
models = {}
with args.input.open() as stream:
    for line in stream:
        model, n, a = map(int, line.split())
        rows = [tuple(map(int, next(stream).split())) for _ in range(n)]
        origins = [tuple(map(int, next(stream).split())) for _ in range(a)]
        assert model not in models and all(len(r)==9 for r in rows)
        models[model] = rows,origins
assert set(models) == set(range(53))
archived = {}
for file in sorted(root.glob("c13-arc-classes-*-?.json")):
    model = int(file.stem.split("-")[-2])
    classes = json.loads(file.read_text())["classes"]
    archived[model, tuple(sorted(map(tuple, classes)))] = file.name
assert len(archived)==3
stats = Counter()
found = {}
trace = set()
ended = set()
windows = math.comb(13,13-args.retained)
windows = (windows+12)//13
for line in args.output.read_text().splitlines():
    action, *parts = line.split()
    data = list(map(int, parts))
    model = data[0]
    rows,origins = models[model]
    if action == "start":
        assert data[1:] == [len(rows),len(origins)]
    elif action == "end":
        assert model not in ended
        ended.add(model)
        assert data[1] == sum(m==model for m,_ in found)
    elif action == "SOLUTION":
        model, anchor, window, *indices = data
        assert len(set(indices))==len(indices)==39 and all(0<=i<len(rows) for i in indices)
        assert len(set(origins[anchor])&set(indices))>=args.retained
        classes = tuple(sorted(rows[i] for i in indices))
        counts = Counter(t for c in classes for t in c)
        assert len(counts)==117 and set(counts.values())=={3}
        assert all(len(set(r)&set(s))<=1 for i,r in enumerate(classes) for s in classes[:i])
        assert (model,classes) not in found
        found[model,classes] = archived[model,classes]
    elif action in {"result","inadmissible","capacity"}:
        model, anchor, window = data[:3]
        assert 0<=anchor<len(origins) and 0<=window<windows and (model,anchor,window) not in trace
        trace.add((model,anchor,window))
        if action=="result":
            pool, nodes, cut, leaves = data[3:]
            assert cut==0 and pool>=0 and nodes>0 and leaves>=0
            stats["visited"] += nodes
            stats["leaf_occurrences"] += leaves
            stats["searches"] += 1
        else:
            stats["invalid_initial_subsets"] += 1
    else:
        raise ValueError("unexpected record "+action)
assert ended==set(models)
assert len(trace)==windows*sum(len(a) for _,a in models.values())
assert set(found)==set(archived)
print(json.dumps(dict(retained=args.retained, models=len(models),
                      full_class_orbits=sum(len(a) for _,a in models.values()),
                      tested_subsets=len(trace), distinct_tables=sorted(found.values()), **stats,
                      input_sha256=hashlib.sha256(args.input.read_bytes()).hexdigest(),
                      output_sha256=hashlib.sha256(args.output.read_bytes()).hexdigest()), indent=2))
