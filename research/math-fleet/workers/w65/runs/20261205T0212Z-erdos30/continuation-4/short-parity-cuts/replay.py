"""Independent certificate replay; no triangle search or phase-tuple enumeration."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
from array import array
import json
import sys

root = Path(__file__).parent
evidence = json.loads((root / "evidence.json").read_text())

def check(record):
    raw = (root / record["file"]).read_bytes()
    assert len(raw) == record["bytes"]
    assert sha256(raw).hexdigest() == record["sha256"]
    data = json.loads(raw)
    q, V, L = (data[k] for k in ("q", "V", "L"))
    assert V == q*q-1 and L == V//64 and 3*L < V
    poly = int(data["poly"], 16)
    x = 1
    pw = array("I")
    for i in range(V):
        pw.append(x)
        x <<= 1
        if x & (V+1):
            x ^= poly
        assert x != 1 or i == V-1
    assert x == 1
    D = [i for i in range(V) if pw[i] ^ pw[q*i%V] == 1]
    E = sorted(5*i%V for i in D)
    assert len(D) == len(set(E)) == q
    tables = []
    for A in (D, E):
        table = {}
        for i,a in enumerate(A):
            for j,b in enumerate(A):
                r = (a-b)%V
                if 0 < r <= L:
                    assert r not in table
                    table[r] = (i,j)
        assert set(table) == {r for r in range(1,L+1) if r%(q+1)}
        tables.append(table)
    events = [Counter(), Counter()]
    degree, seen = Counter(), set()
    for circuit in data["circuits"]:
        assert len(circuit) == 3 and len(set(circuit)) == 3
        assert not seen.intersection(circuit)
        seen.update(circuit)
        incidence = Counter()
        for side,A in enumerate((D,E)):
            intervals = []
            for r in circuit:
                i,j = tables[side][r]
                incidence[side,i] += 1
                incidence[side,j] += 1
                start = (-A[j]-r)%V
                end = start+r
                intervals.append((start,min(end,V)))
                if end > V:
                    intervals.append((0,end-V))
            merged = []
            for a,b in sorted(intervals):
                if merged and a <= merged[-1][1]:
                    merged[-1][1] = max(b,merged[-1][1])
                else:
                    merged.append([a,b])
            for a,b in merged:
                events[side][a] += 1
                events[side][b] -= 1
        assert len(incidence) == 6 and all(n == 2 for n in incidence.values())
        degree.update(incidence.keys())
    maxima = []
    for event in events:
        running = best = argmax = 0
        for at,change in sorted(event.items()):
            running += change
            if running > best:
                best,argmax = running,at
        assert running == 0
        maxima.append((best,argmax))
    T = len(data["circuits"])
    clean = max(0,T-2*maxima[0][0]-2*maxima[1][0])
    result = dict(q=q,L=L,rows=len(tables[0]),packed=T,
        max_D=maxima[0][0],argmax_D=maxima[0][1],
        max_E=maxima[1][0],argmax_E=maxima[1][1],
        max_label_degree=max(degree.values(),default=0),clean=clean)
    for key,value in result.items():
        assert value == record[key], (key,value,record[key])
    result["sha256"] = sha256(raw).hexdigest()
    return result

if __name__ == "__main__":
    print(json.dumps({"python":sys.version.split()[0],
        "certificates":[check(r) for r in evidence["certificates"]]},sort_keys=True))
