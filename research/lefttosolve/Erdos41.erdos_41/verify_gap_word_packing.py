"""Direct checks of the factor-word split and finite translate-packing lemma."""
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib
import json


def verify(a, L):
    triples = [sum(t) for t in combinations_with_replacement(a,3)]
    assert len(set(triples))==len(triples)
    gaps={y-x for x in a for y in a if y>x}
    m=max(sum(x<=y<x+L for y in a) for x in a)
    bank=next([y for y in a if x<=y<x+L] for x in a
              if sum(x<=y<x+L for y in a)==m)
    bankdiff={y-x for x in bank for y in bank if y>x}
    bypair={}
    allwords=set()
    independent=set()
    for t in range(-L-max(a)-2,2*max(a)+L):
        I=tuple(i for i in range(L) if t+i in gaps)
        allwords.add(I)
        inside=[(i,j) for i in I for j in I if i<j and j-i in gaps]
        if not inside:
            independent.add(I)
        else:
            for ij in inside:
                bypair.setdefault(ij,set()).add(I)
    assert all(len(words)<=2*(2*L+1)+L for words in bypair.values())
    circuits=0
    paid=0
    for mask in range(1<<L):
        I=[i for i in range(L) if mask>>i&1]
        M=len(I)
        edges=sum(y-x in bankdiff for x in I for y in I if x<y)
        assert (2*edges+m*M)*(2*L)>=m*m*M*M
        circuits+=1
        if edges==0:
            paid+=1
    return dict(sites=a,L=L,m=m,words=len(allwords),independent_words=len(independent),
                largest_native_pair_word_count=max(map(len,bypair.values()),default=0),
                true_window_graphs=circuits,bank_independent_masks=paid)


def graft(p,old):
    b=20*p
    T=10*b*b*p
    new=[T+b*b*x+b*(x*x%p)+x**3%p for x in range(p) if x**3%p not in old]
    row=sorted(old+new)
    assert len(row)==p and len({x%p for x in row})==p
    triples=[sum(t) for t in combinations_with_replacement(row,3)]
    assert len(set(triples))==len(triples)
    L=12*b*b*p
    assert max(row)<L
    return dict(p=p,old=old,row_size=p,L=L,independent_positions=L//p,triples=len(triples))


def b4_gadget():
    L=48
    old=[0,1,5]
    old_two={x+y for x in old for y in old}
    banned={x-y for x in old_two for y in old_two}
    used=[d for d in range(L//4,L//2+1) if d not in banned]
    row=list(old)
    centers={}
    for i,d in enumerate(used):
        x=1000**(3*i+2)
        a=1000**(3*i+3)
        b=1000**(3*i+4)
        row.extend((a,a+x,b,b+x+d))
        centers[d]=x
    sums=[sum(t) for t in combinations_with_replacement(row,4)]
    assert len(set(sums))==len(sums)
    gaps={a-b for a in row for b in row if a>b}
    words=set()
    for d,x in centers.items():
        assert {z-x for z in gaps if -L <= z-x <= 2*L} == {0,d}
        for j in range(L-d):
            words.add((j,j+d))
    assert len(words)==sum(L-d for d in used)
    return dict(L=L, vertices=len(row), prescribed=used, ordinary_four_sums=len(sums),
                two_ones_words=len(words))


if __name__=='__main__':
    rows=[[0,1,4,13,32],[0,2,7,29,106],[0,1,8,64,512,4096]]
    result=dict(sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                samples=[verify(a,L) for a in rows for L in (6,9,12)],
                b4=b4_gadget(),
                sharp_donors=[graft(p,[0,1,4,13]) for p in (17,23,29,41,47,59)])
    print(json.dumps(result,indent=2))
