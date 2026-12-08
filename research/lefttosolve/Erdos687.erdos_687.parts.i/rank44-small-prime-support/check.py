from pathlib import Path
import json, os, subprocess, sys
here = Path(__file__).resolve().parent
data = json.loads((here/"direct-30.json").read_text())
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
