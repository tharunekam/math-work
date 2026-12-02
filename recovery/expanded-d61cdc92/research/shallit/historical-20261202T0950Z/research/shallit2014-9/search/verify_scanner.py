"""Independently check condensation residues against exact small determinants."""
import json
from pathlib import Path
import random
import subprocess
import tempfile
import sympy

HERE = Path(__file__).resolve().parent
P = 2**61 - 1
cases = [[1, 1, 2, 3, 5, 8, 13, 21, 34], [1]*9, [0, 1, 2, 3]]
rng = random.Random(730941)
cases += [[rng.randrange(1, 1000) for _ in range(17)] for _ in range(8)]
checked = 0
with tempfile.TemporaryDirectory() as tmp:
    for index, a in enumerate(cases):
        path = Path(tmp) / f"case{index}.txt"
        path.write_text(" ".join(map(str, a)))
        run = subprocess.run([str(HERE / "hankel_scan"), str(path), "9", "1"], text=True, capture_output=True)
        assert run.returncode in (0, 2), run.stderr
        rows = [json.loads(line) for line in run.stdout.splitlines()]
        terminal = rows[-1]
        if run.returncode == 0:
            m = min(9, (len(a)+1)//2)
            assert terminal["status"] == "all_scanned_nonzero_mod_prime"
            assert terminal["checked"] == m*(len(a)+1-m)
            assert sum("residue" in row for row in rows) == terminal["checked"]
        else:
            assert terminal["status"] in ("modular_zero", "stopped_before_zero_division")
        for line in run.stdout.splitlines():
            row = json.loads(line)
            if "residue" in row:
                n, k = row["order"], row["offset"]
                exact = sympy.Matrix(n, n, lambda i, j: a[k+i+j]).det(method="domain-ge")
                assert int(exact) % P == row["residue"], (index, k, n, exact, row)
                checked += 1
            if row.get("status") == "modular_zero":
                n, k = row["order"], row["offset"]
                exact = sympy.Matrix(n, n, lambda i, j: a[k+i+j]).det(method="domain-ge")
                assert int(exact) % P == 0
    path.write_text("1 2 18446744073709551616")
    bad = subprocess.run([str(HERE / "hankel_scan"), str(path)], text=True, capture_output=True)
    assert bad.returncode == 1
    path.write_text("1 2 3")
    bad = subprocess.run([str(HERE / "hankel_scan"), str(path), "0"], text=True, capture_output=True)
    assert bad.returncode == 1
print(json.dumps({"status": "passed", "independent_exact_determinants": checked, "cases": len(cases), "prime": P}))
