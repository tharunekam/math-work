"""Recover manufactured rows with a CRT collision only at the two extremes."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile

from prime_power_search import factor
from split_search import reconstruct


def make_roots(q, flip_last):
    parts = [(p, 2 * a) for p, a in sorted(factor(q).items())]
    blocks = [(p, e) for p, e in parts if p != 2 or e > 2]
    assert len(blocks) == 3
    patterns = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]
    patterns.append((-1, -1, -1) if flip_last else (1, 1, 1))
    roots = []
    modulus = q * q
    for i, pattern in enumerate(patterns):
        terms = 0
        signs = dict(zip(blocks, pattern))
        for p, e in parts:
            m = p ** e
            s = signs.get((p, e), 1)
            if p == 2 and e > 2 and i % 2 == 0:
                s += m // 2
            cofactor = modulus // m
            terms += s * cofactor * pow(cofactor, -1, m)
        roots.append((terms % modulus) + (i + 1) * modulus)
    assert roots == sorted(roots)
    assert all(math.gcd(u, q) == 1 and (u*u - 1) % modulus == 0 for u in roots)
    effective_modulus = modulus if q % 2 else modulus // 2
    collisions = [(i, j) for i in range(5) for j in range(i+1, 5)
                  if (roots[j]-roots[i]) % effective_modulus == 0
                  or (roots[j]+roots[i]) % effective_modulus == 0]
    assert collisions == [(0, 4)]
    return roots


def run_control(binary, q, flip_last):
    roots = make_roots(q, flip_last)
    # The desired offset is 1/q² - 7, which tests a negative rational row.
    columns = [(u*u-1)//(q*q) + 7 for u in roots]
    assert all((c-7)*q*q+1 == u*u for c, u in zip(columns, roots))
    results = []
    for k in (1, 2, 3):
        d1, d2 = columns[0]-columns[k], columns[4]-columns[k]
        assert d1 < 0 < d2
        f1, f2 = factor(-d1), factor(d2)
        primes = sorted(f1.keys() | f2.keys())
        data = ["1", f"-1 1 {len(primes)}"]
        data.extend(f"{p} {f1.get(p, 0)} {f2.get(p, 0)}" for p in primes)
        proc = subprocess.run([binary], input="\n".join(data)+"\n", text=True,
                              check=True, capture_output=True)
        lines = proc.stdout.splitlines()
        assert lines[0] == "task 0"
        found = set()
        task = (0, 0, 4, k, d1, d2, f1, f2, 0)
        for line in lines[1:]:
            reconstruct(*map(int, line.split()), task, None, found)
        assert (roots[k], q) in found
        results.append({"anchor": k, "anchor_root": roots[k],
                        "reduced_denominator": q, "candidates": len(found)})
    return {"denominator": q, "opposite_at_extremes": flip_last,
            "columns": columns, "offset_numerator": 1-7*q*q,
            "offset_denominator": q*q, "roots": roots, "anchors": results}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    opt = parser.parse_args()
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(dir=here) as tmp:
        binary = Path(tmp) / "split_pairs"
        subprocess.run(["c++", "-std=c++17", "-O2", str(here/"split_pairs.cpp"),
                        "-o", str(binary)], check=True)
        cases = [run_control(binary, q, flip) for q in (60, 105, 210, 945)
                 for flip in (False, True)]
    sources = {s: hashlib.sha256((here/s).read_bytes()).hexdigest()
               for s in ["split_pairs.cpp","split_search.py","prime_power_search.py"]}
    record = {"method": "A manufactured known negative row with exactly one sign collision, "
                        "at opposite ends of five increasing integer columns. All three "
                        "remaining base columns lie strictly between the two endpoints.",
              "sources_sha256": sources, "fixtures": len(cases),
              "expected_positive_recoveries": 3*len(cases), "cases": cases}
    opt.output.write_text(json.dumps(record, indent=2)+"\n")
    print(f"Recovered all {3*len(cases)} interior-anchor rows")
