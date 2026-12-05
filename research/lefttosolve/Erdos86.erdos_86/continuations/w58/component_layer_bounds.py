"""Literal finite-cube replay of the component and density laws for two-layer extensions."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
import json


@lru_cache(None)
def geometry(n):
    edges = [(x, x | (1 << i)) for i in range(n)
             for x in range(1 << n) if not x & (1 << i)]
    index = {e:t for t,e in enumerate(edges)}
    squares = []
    for i,j in combinations(range(n), 2):
        for x in range(1 << n):
            if x & ((1 << i)|(1 << j)): continue
            a,b = x | (1<<i),x | (1<<j)
            edges0 = tuple(1 << index[e] for e in [(x,a),(b,a|b),(x,b),(a,a|b)])
            squares.append((sum(edges0),edges0[0]|edges0[1],edges0[2]|edges0[3]))
    return edges,index,squares


def statistics(n,mask):
    edges,_,squares=geometry(n)
    V=1<<n
    row=[[] for _ in range(V)]
    for i,(x,y) in enumerate(edges):
        if mask>>i&1:row[x].append(y);row[y].append(x)
    seen=set(); imbalance=0;isolates=set()
    for x in range(V):
        if x in seen:continue
        if not row[x]:isolates.add(x)
        todo=[x];seen.add(x);charge=0
        while todo:
            y=todo.pop()
            charge+=1 if y.bit_count()%2==0 else -1
            for z in row[y]:
                if z not in seen:seen.add(z);todo.append(z)
        imbalance+=abs(charge)
    counts=Counter((mask & s).bit_count() for s,_,_ in squares)
    opposite=sum((mask&s) in (a,b) for s,a,b in squares)
    assert sum((2*len(neigh)-n)**2 for neigh in row)==n*V+8*(counts[0]+counts[4]-opposite)
    return dict(B=Q(imbalance,V),I=Q(len(isolates),V),isol=isolates,
                D=Q(2*mask.bit_count(),V)-Q(n,2),p=Q(mask.bit_count(),len(edges)) if edges else Q(0),
                full=counts[4],empty=counts[0])


def proper_colors(n,H):
    edges=geometry(n)[0];V=1<<n
    return [s for s in range(1<<V)
            if all((s>>x^s>>y)&1 for i,(x,y) in enumerate(edges) if H>>i&1)]


def make_product(m,H,k,A,B,color):
    V=1<<m;edges,index,_=geometry(m+k);g=0
    for t,(x,y) in enumerate(geometry(m)[0]):
        if H>>t&1:
            for z in range(1<<k):g|=1<<index[x+z*V,y+z*V]
    for t,(y,z) in enumerate(geometry(k)[0]):
        for x in range(V):
            mask=A if color>>x&1 else B
            if mask>>t&1:g|=1<<index[x+y*V,x+z*V]
    return g


def inspect_step(m,H,k,A,B,color,parts):
    h,a,b,u=parts
    assert not h['full'] and not a['full'] and not b['full'] and A&B==0
    g=make_product(m,H,k,A,B,color);new=statistics(m+k,g)
    V=1<<m
    alpha=Q(sum((color>>x)&1 for x in h['isol']),V); beta=h['I']-alpha
    mu=Q(2*color.bit_count()-V,V)
    assert not new['full'] and abs(mu)<=h['B']
    assert new['B']==(h['B']-h['I'])*u['B']+alpha*a['B']+beta*b['B']
    assert new['I']==alpha*a['I']+beta*b['I']
    p=(u['p']+mu*(a['p']-b['p']))/2
    assert new['D']-h['D']==k*(p-Q(1,2))
    depletion=h['B']-new['B']
    lower=(h['B']-h['I'])*u['p']+alpha*a['p']+beta*b['p']
    assert 2*p-u['p']<=lower<=depletion
    if A|B==(1<<len(geometry(k)[0]))-1:
        assert new['B']<=h['I'] and k*new['I']<=h['I']
        assert new['D']-h['D']==mu*a['D'] and 4*a['D']**2<=k
    return g,new


def main():
    counts=Counter()
    for k in (2,3):
        full=(1<<len(geometry(k)[0]))-1
        for f in range(full+1):
            a=statistics(k,f)
            assert a['B']<=1-a['p']
            if a['full'] or a['empty']:continue
            b=statistics(k,full^f)
            assert max(a['I'],b['I'])*k<=1 and 4*a['D']**2<=k
            counts[f'covered_square_free_Q{k}']+=1
    stats={i:statistics(2,i) for i in range(16)}
    for H in range(15):
        for color in proper_colors(2,H):
            counts['proper_colored_Q2_bases']+=1
            for A,B in product(range(15),repeat=2):
                if A&B:continue
                inspect_step(2,H,2,A,B,color,(stats[H],stats[A],stats[B],stats[A|B]))
                counts['all_disjoint_Q2_by_Q2_steps']+=1
                counts['complement_Q2_by_Q2_steps']+=A|B==15
    # Independent multistep examples with arbitrary choices of component orientations.
    for complement in [False,True]:
        for start in [0,1,3,5,14]:
            m=2;g=start;h=stats[g];seed=h;largest=total=0;loss=Q(0)
            for t in range(3):
                k=2+(t==1);full=(1<<len(geometry(k)[0]))-1
                A=1 if k==2 else 0x5af
                if k==3 and (statistics(k,A)['empty'] or statistics(k,A)['full']):A=0x999
                B=(full^A) if complement else (full^A)&0x55
                assert not statistics(k,A)['full'] and not statistics(k,B)['full']
                # Cube parity is a proper coloring, also after a component-specific reversal
                # on any singleton. This avoids enumerating all colors of the larger product.
                color=sum((int(x.bit_count()%2==1) ^ int(x in h['isol']))<<x for x in range(1<<m))
                u=statistics(k,A|B);loss+=k*(1-u['p']);total+=k;largest=max(largest,k)
                g,h=inspect_step(m,g,k,A,B,color,(h,statistics(k,A),statistics(k,B),u));m+=k
                assert 2*(h['D']-seed['D'])<=largest*(seed['B']-h['B'])-loss
                if complement:
                    assert 4*(h['D']-seed['D'])**2<=total*(seed['B']**2+Q(4,3)*seed['I']**2)
            counts['three_step_'+('complement' if complement else 'disjoint')+'_towers']+=1
    print(json.dumps(counts,sort_keys=True,indent=2))


if __name__=='__main__':
    main()
