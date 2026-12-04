"""Enumerate the deterministic exact-three subfamily, independently of its proof."""

for p in (7,11,19,23,31,43,47,59,67,71,79,83,103,107):
    sq={i*i%p for i in range(1,p)}
    for d in range(1,p):
        assert len(sq & {(x+d)%p for x in sq})==(p-3)//4
    g=0
    labels=set()
    points=[(x,0) for x in range(p)]+[(x,2) for x in sq]
    for h in range(p):
        if h in (0,1,2) or (1-h*h)%p not in sq or (1-(2-h)**2)%p not in sq:continue
        g+=1
        count_h=0
        for a in range(p):
            v=frozenset((x,y) for x,y in points if ((x-a)**2+(y-h)**2)%p==1)
            if len(v)!=3:continue
            assert all(((x-u)**2+(y-w)**2)%p!=4 for x,y in v for u,w in v)
            assert v not in labels
            labels.add(v)
            count_h+=1
        assert count_h==(p+1)//2
    assert len(labels)==g*(p+1)//2
    print(f'p={p}, points={(3*p-1)//2}, admissible heights={g}, selected exact-three circles={len(labels)}')
