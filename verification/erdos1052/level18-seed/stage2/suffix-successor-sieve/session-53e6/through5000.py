"""Find all level-18 cofactor candidates through 5000 by prime factorization."""
from pathlib import Path
import json
import runpy

here = Path(__file__).resolve().parent
review = runpy.run_path(str(here / "classify.py"))
factors, excluded = review["factors"], review["exclusion"]
survivors = []
for n in range(1, 5001, 4):
    if all(p != 53 and e == 1 and not excluded(p) for p, e in factors(n).items()):
        survivors.append(n)
print(json.dumps(survivors))
