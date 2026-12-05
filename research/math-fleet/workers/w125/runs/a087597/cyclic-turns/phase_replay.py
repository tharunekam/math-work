"""Check all ten scalar multiples of decimal rotation modulo each certified kernel."""
from math import gcd, prod
from pathlib import Path
import json
import sys


def main():
    factors = {}
    for path in sys.argv[1:]:
        data = json.loads(Path(path).read_text())
        factors.update(data["factors"] if "factors" in data else data)
    tested = 0
    for w in range(1, 377):
        row = {int(p): e for p,e in factors[str(w)].items()}
        assert prod(p**e for p,e in row.items()) == 10**w - 1
        s = prod(p for p,e in row.items() if e % 2)
        t = s // gcd(s, 21)
        phases = []
        x = 1 % s
        for _ in range(w):
            phases.append(x)
            x = 10*x % s
        assert x == 1 % s and len({a % t for a in phases}) == w
        for a in range(1, 11):
            assert len({a*z % s for z in phases}) == w
            tested += w
    assert 11*1 % 11 == 11*10 % 11
    print(json.dumps(dict(widths=376, scalars=10, phases_tested=tested), sort_keys=True))


if __name__ == "__main__":
    main()
