"""Verify the eight mixed half policies on every unordered pair of capacity vertices."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
POLYTOPE = ROOT.parent / "capacity-polytope"
POLICIES = [(21191,27), (23235,12), (26127,18), (30215,43),
            (37575,43), (37827,18), (46095,12), (46599,27)]

def verify_example(edges):
    record = json.loads((ROOT / "example.json").read_text())
    v = record["capacity_numerators"]
    den = record["common_denominator"]
    adjacent = [[] for _ in v]
    for a, b in edges:
        adjacent[a].append(b)
        adjacent[b].append(a)
    count = 1 << len(v)
    masses, internal = [0]*count, [0]*count
    def neighbors(j, mask):
        return sum(v[k] for k in adjacent[j] if mask >> k & 1)
    for mask in range(1, count):
        prev = mask & (mask-1)
        j = (mask ^ prev).bit_length()-1
        masses[mask] = masses[prev]+v[j]
        internal[mask] = internal[prev]+2*v[j]*neighbors(j,prev)
    tested = 0
    low = pair = den**2
    x, y = record["sparse_mask"], record["paired_mask"]
    observed = set()
    for mask in range(count):
        need = den//2-masses[mask]
        if need<0: continue
        for j, weight in enumerate(v):
            if mask>>j & 1 or need>weight: continue
            other = (count-1) ^ mask ^ (1<<j)
            first = internal[mask]+2*need*neighbors(j,mask)
            second = internal[other]+2*(weight-need)*neighbors(j,other)
            tested += 1
            low = min(low,first)
            pair = min(pair,first+second)
            if (mask,j)==(x["mask"],x["pivot"]):
                assert (need,first)==(x["pivot_numerator"],x["ordered_energy_numerator"])
                observed.add("individual")
            if (mask,j)==(y["mask"],y["pivot"]):
                assert (need,[first,second])==(y["pivot_numerator"],y["ordered_energy_numerators"])
                observed.add("paired")
    assert observed=={"individual","paired"} and tested==record["examined_mask_pivots"]
    assert low==x["ordered_energy_numerator"] and pair==y["combined_ordered_energy_numerator"]


def main():
    graph = json.loads((ROOT.parent / "graph-audit.json").read_text())
    verify_example(graph["edges"])
    vertices = []
    for chunk in json.loads((POLYTOPE / "receipt.json").read_text())["chunks"]:
        data = (POLYTOPE / chunk["file"]).read_bytes()
        assert sha256(data).hexdigest() == chunk["sha256"]
        assert len(vertices) == chunk["start"]
        vertices += [list(map(int, line.split(" | ")[0].split())) for line in data.decode().splitlines()]
    assert len(vertices) == 19688 and vertices == sorted(vertices)
    policies = []
    for mask, weight in POLICIES:
        first = [0] * 16
        second = [0] * 16
        for a, b in graph["edges"]:
            (first if mask >> a & 1 else second)[b] += 1
            (first if mask >> b & 1 else second)[a] += 1
        order = sorted(range(16), key=lambda j: first[j] - second[j])
        policies.append((weight, first, second, order))
    worst = F(0)
    for v in vertices:
        mass = sum(v)
        total = 0
        for weight, first, second, order in policies:
            remaining = mass
            for j in order:
                take = min(remaining, 2 * v[j])
                remaining -= take
                total += weight * (take * first[j] + (2*v[j]-take) * second[j])
        worst = max(worst, F(total, 6400*mass))
    assert worst == F(99,1280)
    t = F(239,1000)
    assert (1-t)**2*F(83,1280) + 2*t*(1-t)*worst + t*t/4 < F(2,25)
    rows = [[len(graph["edges"]),len(vertices)], *graph["edges"], *POLICIES, *vertices]
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "uniform"
        subprocess.run(["c++","-O3","-march=native","-std=c++20","-Wall","-Wextra",
                        "-pedantic",str(ROOT/"uniform.cpp"),"-o",str(binary)],check=True)
        result = subprocess.run([binary],input="".join(" ".join(map(str,x))+"\n" for x in rows),
                                text=True,capture_output=True,check=True)
    k, pairs, i, j, excess = map(int,result.stdout.split())
    assert k >= 239 and pairs == 193818516 and excess > 0
    observed = dict(radius_per_thousand=k, vertex_pairs=pairs,
                    next_grid_witness=[i,j], failed_numerator=excess)
    expected = ROOT / "receipt.json"
    if expected.exists():
        assert observed == json.loads(expected.read_text())
    print(json.dumps(observed, indent=2))

if __name__ == "__main__":
    main()
