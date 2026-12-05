"""Cross-check the factor-free test against certified squarefree parts at 374 widths."""
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd, prod
from pathlib import Path
import json, sys


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        a, n = n, a
        if a % 4 == n % 4 == 3:
            sign = -sign
        a %= n
    return sign if n == 1 else 0


def main():
    here = Path(__file__).resolve().parent
    spec = spec_from_file_location("two_jumps", here / "replay.py")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    factors = {}
    for path in sys.argv[1:]:
        d = json.loads(Path(path).read_text())
        factors.update(d["factors"] if "factors" in d else d)
    checked = 0
    for w in range(3, 377):
        row = {int(p): e for p,e in factors[str(w)].items()}
        assert prod(p**e for p,e in row.items()) == 10**w - 1
        s = prod(p for p,e in row.items() if e%2)
        direct = set()
        for a,b in module.PAIRS:
            g = gcd(a,b)
            t = s//gcd(s,g)
            assert jacobi(10,t)==1
            if jacobi(-(a//g)*(b//g),t)==1:
                direct.add((a,b))
            checked += 1
        assert direct == module.support(*module.width_data(w)), w
    print(json.dumps(dict(widths=374, jacobi_tests=checked), sort_keys=True))


if __name__=="__main__":
    main()
