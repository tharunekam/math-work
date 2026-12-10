# Independent integer rearrangements, including the direct LLL inequality.
assert 1619**10 < 128*1000**10
assert 17**4 < 2*16**4
assert 49*5-56*4 >= 20
for D in range(1001):
    n=2*(D+1)
    assert 2*(n-1)**D > n**D
    for r in (1,2,3,7):
        k=max(16,-(-28*(D+1)//r))
        assert k*r>=28*(D+1) and (1<<k)>=16*r
print('direct integer LLL inequality and capacity thresholds pass')
