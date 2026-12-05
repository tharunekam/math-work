"""Check the exact local constants in the four least-ordinary-index asymptotics."""
from math import gcd
import json
from pathlib import Path

root = Path(__file__).resolve().parent
for row in json.loads((root / "least-ordinary-density.json").read_text()):
    a, m = int(row["input_class"]), int(row["modulus"])
    s, period = row["least_ordinary_index"], row["period"]
    factors = []
    b, q = m, 2
    while q*q <= b:
        if b%q == 0:
            factors.append(q)
            while b%q == 0:
                b //= q
        q += 1
    if b > 1:
        factors.append(b)
    phi = m
    for q in factors:
        phi = phi//q*(q-1)
    assert phi == int(row["totient"])
    fib = [0, 1]
    for _ in range(s):
        fib.append(fib[-1]+fib[-2])
    good = []
    x, y = 0, 1
    for t in range(period):
        assert t == 0 or (x, y) != (0, 1)
        for u in range(2, s):
            residual = (a-fib[u]-x*x)%m
            if (fib[u]%2 or x%2) and residual%2:
                assert gcd(residual, m)>1 and residual not in factors
        if (fib[s]%2 or x%2) and gcd(a-fib[s]-x*x, m) == 1:
            good.append(t)
        x, y = y, (x+y)%m
    assert (x,y) == (0,1)
    assert len(good) == row["good_phases"]
    assert min(t if t>=2 else t+period for t in good) == row["first_square_index"]
    assert 2*period*phi == int(row["coefficient_denominator"])*len(good)
    print("least ordinary index",s,"on",a,"mod",m,"coefficient = 1 /",row["coefficient_denominator"],"log(phi)")
