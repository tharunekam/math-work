from itertools import combinations_with_replacement


def bh(row,h):
    v=list(map(sum,combinations_with_replacement(row,h)))
    return len(v)==len(set(v))


cases=0
for h in (2,3,4):
    for row in [tuple((h+1)**i for i in range(1,9)),(1,)]:
        assert bh(row,h)
        for mask in range(1<<len(row)):
            b=[(h+1)*t if (mask>>i)&1 else 1-(h+1)*t for i,t in enumerate(row)]
            assert bh(b,h)
            cases+=1
print(f'{cases} ordered color partitions checked at orders two through four')
