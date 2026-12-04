"""Generate exactly the C181 finite gap, replay it with Python Fractions.

This does not prove the all-n statement and does not replace a Lean check.
"""
import concurrent.futures
import hashlib
import json
import pathlib
import subprocess
from datetime import datetime, timezone
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent
OUT = ROOT / "witnesses129-257"
OUT.mkdir(exist_ok=True)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def run(n):
    out = OUT / f"n{n}.json"
    for seed in [404, 405, 406]:
        proc = subprocess.run([str(ROOT / "finite_graph_search"), str(n), "30", str(seed)],
                              capture_output=True, text=True, timeout=35)
        (OUT / f"n{n}-seed{seed}.log").write_text(proc.stderr)
        if proc.returncode:
            continue
        r = json.loads(proc.stdout)
        a = r["path"]
        assert r["n"] == n
        assert sorted(a) == list(range(1, n + 1))
        total = sum((Fraction(1, x*x-y*y) for x, y in zip(a, a[1:])), Fraction(0))
        assert total == 0, (n, total)
        d = r["denominator"]
        assert all(d % (x*x-y*y) == 0 for x, y in zip(a, a[1:]))
        r["fraction_replay"] = {"permutation": True, "sum_numerator": 0, "sum_denominator": 1}
        out.write_text(json.dumps(r, separators=(",", ":")) + "\n")
        return {"n": n, "path": str(out.relative_to(ROOT)), "sha256": digest(out), "verified": True}
    return {"n": n, "verified": False, "status": "UNKNOWN after bounded search"}

started = datetime.now(timezone.utc).isoformat()
results = []
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    for r in pool.map(run, range(129, 258)):
        results.append(r)
        print(json.dumps({"n": r["n"], "verified": r["verified"]}), flush=True)

receipt = {
    "scope": "finite MO316208 witnesses n=129..257, with no endpoint constraint",
    "all_n_proof": False,
    "lean_checked": False,
    "started_utc": started,
    "finished_utc": datetime.now(timezone.utc).isoformat(),
    "generator_sha256": digest(ROOT / "finite_graph_search.cpp"),
    "driver_sha256": digest(pathlib.Path(__file__)),
    "executable_sha256": digest(ROOT / "finite_graph_search"),
    "method_attribution": ["w09 archived graph_search.cpp", "romius 2026-11-30 integer-weight graph note"],
    "count": len(results),
    "verified_count": sum(r["verified"] for r in results),
    "complete_interval": all(r["verified"] for r in results),
    "checks": ["sorted labels exactly 1..n", "independent fractions.Fraction adjacency sum equals zero", "every edge denominator divides D"],
    "results": results,
}
(ROOT / "finite129-257-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
if not receipt["complete_interval"]:
    raise SystemExit(1)
