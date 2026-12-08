from itertools import count

B = 2057
P = 34359738370
P_search = 786432000000002


def loss(r):
    # floor(log_53((52/53)*2057^r)), computed with integers only
    x = 52 * B**r
    k = 0
    while 53**(k+2) <= x:
        k += 1
    assert 53**(k+1) <= x < 53**(k+2)
    return k


def test(m, D, p, even=False):
    rows = []
    for t in count():
        if 2*p*B**t > 53**D+1:
            break
        ls = [loss(r) for r in range(1, t+1)]
        if even:
            ls = [l+l%2 for l in ls]
        u = D
        for l in reversed(ls):
            u = 2*u-l
        v = 2**t*D-sum(2**j*l for j,l in enumerate(ls))
        assert u == v
        rows.append((t,u))
    assert rows and max(u for _,u in rows) < m
    print(f'm={m} D<={D} P={p} even={even} tmax={rows[-1][0]} maxU={max(u for _,u in rows)}')


for args in [(262144,35,P), (786432,38,P), (786432,38,P,True),
             (262144,37,P_search), (786432,40,P_search), (786432,40,P_search,True)]:
    test(*args)
