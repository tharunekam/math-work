"""Both searches use the maximal denominator allowed when 487 is the largest prime."""

P = 487
M = (27 * P) ** 2

def representatives():
    yield from range(1, M, P)
    yield from range(0, M, P ** 2)

def absword(s):
    return ''.join(str(abs(ord(x)-ord(y))) for x,y in zip(s, s[1:]))

def forward():
    # First 31 input digits by a single integer quotient, independent of reverse lifting.
    count = passed = 0
    survivors = []
    last_failure = 0
    for r in representatives():
        count += 1
        ds = str((10**31 * r) // M).zfill(31)
        differences = absword(ds)
        prefix = int(differences[:12])
        e = (prefix * M + 10**12 - 1) // 10**12
        if e * 10**12 >= (prefix + 1) * M:
            continue
        passed += 1
        got = str(e * 10**30 // M).zfill(30)
        for step, (a,b) in enumerate(zip(got,differences), 1):
            if a != b:
                last_failure = max(last_failure,step)
                break
        else:
            survivors.append((r,e))
    return count,passed,last_failure,survivors

def reverse():
    # Reconstruct the unadvanced difference numerator from 16 edges before the seam.
    power = 10**17
    inv = pow(M,-1,power)
    count = passed = 0
    survivors = []
    last_failure = 0
    for r in representatives():
        count += 1
        backward = str((-r*inv) % power).zfill(17)
        z = int(absword(backward))
        e = (-M*z) % (10**16)
        if e > M:
            continue
        passed += 1
        a = int(backward[-1])
        nr, ne = r,e
        for step in range(1,31):
            d,nr = divmod(10*nr,M)
            if e == M:
                b = 9
            else:
                b,ne=divmod(10*ne,M)
            if b != abs(a-d):
                last_failure=max(last_failure,step)
                break
            a=d
        else:
            survivors.append((r,e))
    return count,passed,last_failure,survivors

def check_widths():
    import json
    from collections import Counter
    from math import prod
    from pathlib import Path
    root = Path(__file__).resolve().parent.parent
    files = [root / 'h2-screen/lucas100.json',
             root / 'runs/a087597/periods101-200/certificates.json',
             root / 'runs/a087597/periods201-376/factors.json']
    factors = {}
    for path in files:
        data = json.loads(path.read_text())
        factors.update(data.get('factors', data))
    assert sorted(map(int, factors)) == list(range(1,377))
    orders = Counter()
    matches = []
    for k, row in factors.items():
        w = int(k)
        assert prod(int(p)**a for p,a in row.items()) == 10**w - 1
        square_support = prod(int(p) for p,a in row.items() if a >= 2)
        order = next(i for i in range(1,w+1) if pow(10,i,square_support) == 1 % square_support)
        orders[order] += 1
        if order == w:
            matches.append(w)
    assert sorted(matches) == [1]
    return dict(sorted(orders.items()))

if __name__ == '__main__':
    print('orders through 376:',check_widths())
    f,b = forward(),reverse()
    constants=[(j*(M//9),0) for j in range(9)]
    assert sorted(f[-1]) == sorted(b[-1]) == constants
    print('forward:',f[:3], 'reverse:',b[:3], 'constants:',constants)
