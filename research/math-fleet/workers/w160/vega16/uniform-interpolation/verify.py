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

def main():
    graph = json.loads((ROOT.parent / "graph-audit.json").read_text())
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
