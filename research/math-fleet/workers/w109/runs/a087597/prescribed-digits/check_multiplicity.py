from itertools import product
from match import tri, differences, first_index_at_least

def paths(nodes,start,length,step):
    if not length:
        yield (start,)
        return
    for adjacent in (start-step,start+step):
        if adjacent in nodes:
            for rest in paths(nodes,adjacent,length-1,step):
                yield (start,)+rest

for k,h,l in [(7,3,2),(10,4,4),(12,5,5)]:
    prefixes=tuple(paths(range(1,10,2),5,h,2))
    suffixes=[(0,1)+w for w in paths(range(5),2,l-2,1)]
    observed=set()
    for high,low in product(prefixes,suffixes):
        residue=0
        power=10
        for a in low[1:]:
            residue+=2*power*((a-tri(residue)//power)%10)
            power*=10
        modulus=2*power
        start=int(''.join(map(str,high)))*10**(2*k-h)
        n0=first_index_at_least(start)
        n=n0+(residue-n0)%modulus
        m=tri(n)
        assert str(m).startswith(''.join(map(str,high)))
        assert str(m).endswith(''.join(map(str,low[::-1])))
        word=differences(m)
        assert len(word)==2*k and word.startswith('2'*h) and word.endswith('1'*l)
        observed.add(n)
    assert len(observed)==len(prefixes)*len(suffixes)>=3**(h//2+(l-2)//2)
    print(k,h,l,len(prefixes),len(suffixes),len(observed))
