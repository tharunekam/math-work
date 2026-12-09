from pathlib import Path
import json, os, subprocess, sys
here = Path(__file__).resolve().parent
data = json.loads((here/"full-31.json").read_text())
out = subprocess.check_output([sys.argv[1], str(data["limit"]), str(data["budget"])],text=True)
counts = {}
totals = None
for line in out.splitlines():
    kind, *raw = line.split()
    v = list(map(int, raw))
    if kind == "N":
        assert v[0] not in counts
        counts[v[0]] = v[1]
    else:
        assert kind == "T", line
        totals = v
assert totals == [data["orbits"],data["candidates"],data["directStates"],data["maxDirect"]]
assert not data["capped"] and counts == dict(data["nontrivial"])
raw = (here/"primorial-rank44.txt").read_text().splitlines()
assert raw[0] == "44 307" and len(raw)==44
pairs=[tuple(map(int,line.split())) for line in raw[1:]]
assert [q for q, r in pairs] == [n for n in range(3,194,2) if all(n%d for d in range(2,int(n**0.5)+1))]
holes=[x for x in range(1,308) if all(x%q != r for q,r in pairs if q not in {149,179})]
assert holes==[140,158]
print(f"{totals[0]} root phases; {totals[1]} exact branches; {totals[2]} nodes; holes {holes}")

family=json.loads((here/"four-large-prime-family.json").read_text())
half=family["half_rows"]
ps=[p for p,r in half]
assert len(ps)==len(set(ps))==39 and all(2<p<307 for p in ps)
assert all(all(p%d for d in range(2,int(p**0.5)+1)) and 0<=r<p for p,r in half)
unmarked=[x for x in range(309) if all(x%p!=r for p,r in half)]
assert unmarked==[0,134,153,168,194,308]
missing=unmarked[1:-1]
for x in missing:
    assert 0<x<307 and 0<308-x<307
extra=family["example_extra"]
assert extra==[307,311,313,317] and all(all(p%d for d in range(2,int(p**0.5)+1)) for p in extra)
rows=[[2,1]]+[[p,2*r%p] for p,r in half+list(map(list,zip(extra,missing)))]
assert rows==family["ordinary_rows"]
hits=[sum(x%p==r for p,r in rows) for x in range(617)]
assert [x for x,v in enumerate(hits) if not v]==[0,616]
assert sum(hits)==1184
print("Four arbitrary distinct primes >=307 complete the prescribed four holes.")

if len(sys.argv) > 2:
    lines = subprocess.check_output([sys.argv[2]], text=True).splitlines()
    solutions = [row.split(" / ") for row in lines if row.startswith("S ")]
    assert len(solutions) == 1
    prefix, uncovered = solutions[0]
    tokens = prefix.split()
    assert int(tokens[1]) == family["phase"] % 4849845
    selected = [list(map(int, pair.split(":"))) for pair in tokens[2:]]
    assert selected == family["half_rows"]
    assert list(map(int, uncovered.split())) == family["half_remaining"]
    summary = next(row.split() for row in lines if row.startswith("T "))
    assert list(map(int, summary[1:4])) == [2424923, 160669, 1]
    print("Unique extremal 40-prime support verified across all seven-prime phases.", lines[-1])
