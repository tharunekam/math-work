"""Check the affine scanner against a direct cubic-table enumeration, including mixed parity."""
from pathlib import Path
import json
import subprocess
import sys

def direct(n, h):
    f = lambda x: x**3-x
    values = {}
    for z in range(-h,h+1):
        values.setdefault(f(z), []).append(z)
    return [(x,y,z) for x in range(-h,h+1) for y in range(x,h+1)
            for z in values.get(24*n-f(x)-f(y), ()) if y<=z]

for row in json.loads(Path(__file__).with_name("small-complete.json").read_text()):
    n, h = row["n"], row["H"]
    expected = list(map(tuple,row["result"]))
    assert direct(n,h) == expected
    stdout = subprocess.check_output([sys.argv[1],str(n),str(h)],text=True)
    actual = sorted(tuple(map(int,line.split()[1:4])) for line in stdout.splitlines() if line.startswith("point "))
    assert actual == expected,(n,h,expected,actual)
    assert "completed n=" in stdout
    print(f"n={n} H={h} all {len(actual)} points agree, including {sum(all(i%2 for i in x) for x in actual)} all-odd")
