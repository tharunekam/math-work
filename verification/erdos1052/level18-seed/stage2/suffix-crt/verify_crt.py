from itertools import count

M = 2**20
C = 2**18
B = 2057
P = 34359738370
P_SEARCH = 786432000000002


def log_loss(x):
    k = 0
    while 53**(k+2) <= x:
        k += 1
    assert 53**(k+1) <= x < 53**(k+2)
    return k


def cofactor(b):
    c = pow(53, -b, C)
    return c if c >= 1029 else c+C

def loss(r, b):
    sign = (-1)**r
    h = ((2-sign)*pow(53, -b, M)) % M
    c = cofactor(b)
    assert 0 < h < M and h % 2 == 1
    assert (h*pow(53, b, M)+sign) % M == 2
    assert 1029 <= c < 1029+C and c*pow(53, b, C) % C == 1
    x = (53*h-1)*(2*c-1)*B**(r-1)
    assert x >= 52*B**r
    return log_loss(x)


def bound(m, D, t, even, p):
    U = D
    step = 2 if even else 1
    if t == 0: return U
    coef_cap = (53**D+1)//(2*p*B**(t-1))
    for r in range(t, 0, -1):
        upper = min(m//3, U-log_loss(52*B**r))
        b = upper-upper%step
        while b > 0 and (2*cofactor(b)-1 > coef_cap or b+loss(r,b) > U):
            b -= step
        if b <= 0:
            return None
        assert b+loss(r,b) <= U
        U += b
    return U


CASES = [(262144, 38, P, False), (786432, 41, P, False),
         (262144, 38, P, True), (786432, 42, P, True),
         (262144, 40, P_SEARCH, False), (786432, 42, P_SEARCH, False),
         (262144, 40, P_SEARCH, True), (786432, 42, P_SEARCH, True)]

for m,D,p,even in CASES:
    rows = []
    for t in count():
        if 2*p*B**t > 53**D+1:
            break
        u = bound(m,D,t,even,p)
        if u is not None:
            rows.append((u,t))
    assert rows
    maxU, at = max(rows)
    assert maxU < m
    print(f'm={m} D<={D} P={p} even={even} tmax={t-1} maxU={maxU} at={at}')
print('8 exact integer exclusions passed')
