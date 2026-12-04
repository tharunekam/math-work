import ast
import hashlib
import json
import math
import os
import subprocess
import tempfile
from pathlib import Path

base = Path(__file__).resolve().parent
gp = os.environ.get("GP", "gp")
sources = ["../../next-ratio/fields.gp", "../pair.gp", "../mask3/anchor_basis.gp",
           "../mask3/mask3sel.gp", "kummer_fibers.gp", "torsor_fibers.gp"]
run = subprocess.run([gp, "-fq", "-s", "512M", *sources], cwd=base, text=True,
                     capture_output=True, check=True)
if run.stderr:
    raise RuntimeError(run.stderr)
lines = run.stdout.splitlines()

def records(tag):
    return [ast.literal_eval(line[len(tag):]) for line in lines if line.startswith(tag)]

def mask_row(place, is_quartic):
    p, root, basis, flags = place
    if is_quartic:
        flags = [sum(1 << j for j, flag in enumerate(column) if flag) for column in zip(*flags)]
    return p, basis, flags

def degree_one_scan(binary, rows, denominators, initial):
    # Put the most selective places first. Every surviving mask is tested at all places.
    rows = sorted(rows, key=lambda r: sum(bool(v) for v in r[2][:r[0]]) / r[0])
    lines = [[len(rows), initial, len(denominators), *denominators]]
    lines.extend([p, *basis, *flags[:p]] for p, basis, flags in rows)
    table = "\n".join(" ".join(map(str, line)) for line in lines)
    output = subprocess.run([binary], input=table, text=True, capture_output=True, check=True)
    if output.stderr:
        raise RuntimeError(output.stderr)
    return output.stdout.strip().splitlines()

def rational_scan(rows):
    candidates = []
    tested = 0
    for den in range(1, 257):
        for num in range(-512, 513):
            if math.gcd(num, den) != 1:
                continue
            tested += 1
            mask = 63
            for prime, _, flags in rows:
                x = num * pow(den, -1, prime) % prime if den % prime else prime
                mask &= flags[x]
                if mask == 0:
                    break
            if mask:
                candidates.append((num, den, mask))
    return tested, candidates

kummer = [mask_row(r, False) for r in records("LATTICE SIEVE ")]
torsor = [mask_row(r, True) for r in records("FIBER ")]
assert (len(kummer), len(torsor)) == (48, 46)
with tempfile.TemporaryDirectory() as directory:
    binary = Path(directory) / "lattice"
    subprocess.run(["c++", "-O3", "-std=c++17", base / "lattice.cpp", "-o", binary], check=True)
    first = degree_one_scan(binary, kummer, [1, 2, 3, 4, 5, 7, 8, 9, 12], 15)
    second = degree_one_scan(binary, torsor, [1, 2, 3], 63)
rational = rational_scan(torsor)
assert first == ["129140163 0"] and second == ["43046721 0"]
assert rational == (159643, [])
print(json.dumps({"model_coefficient_maxima": records("EXACT COMPACT MODEL ")[0],
                  "quartic_charts": records("INTRINSIC "), "residue_places": [len(kummer), len(torsor)],
                  "weierstrass_presentations_hits": first, "quartic_presentations_hits": second,
                  "reduced_rational_parameters_hits": rational,
                  "fiber_tables_sha256": hashlib.sha256("\n".join(
                      line for line in lines if line.startswith(("LATTICE SIEVE ", "FIBER "))).encode()).hexdigest()},
                 sort_keys=True, indent=2))
