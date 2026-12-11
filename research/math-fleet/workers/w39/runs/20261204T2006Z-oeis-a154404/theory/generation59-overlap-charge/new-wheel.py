from math import isqrt,prod
from collections import Counter
Q=(5,7,11,13);D=12*prod(Q)
reps={tuple(s%q for q in Q):s for s in range(1,D,12) if all(s%q for q in Q)}
assert len(reps)==2880

def fd(n,p):
    if not n:return 0,1
    a,b=fd(n//2,p);c=a*(2*b-a)%p;d=(a*a+b*b)%p
    return (d,(c+d)%p) if n%2 else (c,d)

rows=[tuple(map(int,line.split())) for line in open('periods.tsv')]
assert len(rows)==len(set(r[0] for r in rows))==10
assert Counter(r[2:] for r in rows)=={(7,13):2,(11,13):6,(7,11,13):2}
old={5,11,31,13,29,211,421,79,233,521,859,135721,71,911,141961,21211,767131,8288823481,131,1951,2081,2731,24571,866581,89,199,19801,9901,661,474541,331,39161,86461,900241,518101,4621,229769,988681,9321929,19630381}
assert not old.intersection(r[0] for r in rows)
checks=0
for p,P,*S in rows:
    assert p>2 and all(p%d for d in range(2,isqrt(p)+1))
    assert D%P==0 and tuple(q for q in Q if P%q==0)==tuple(S)
    a,b=0,1;seq=[]
    for j in range(P):
        seq.append(a);a,b=b,(a+b)%p
        assert (a,b)!=(0,1) or j==P-1
    assert (a,b)==(0,1)
    for m in (2,6):
        values={}
        for x,s in reps.items():
            y=tuple(x[Q.index(q)] for q in S);v=seq[m*s%P]
            assert v==fd(m*s,p)[0] and v!=0 and values.setdefault(y,v)==v
            checks+=1
        assert len(values)==len(set(values.values()))==prod(q-1 for q in S)
    print(p,P,*S,'PASS')
assert checks==57600
print('predicate_checks',checks)
