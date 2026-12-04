from math import isqrt
from search import delta,search
known=[]
for n in range(1,14143):
    m=n*(n+1)//2
    for k,q in [(1,6),(2,561)]:
        if 2*k<=len(str(m))<=4*k and delta(m)==q:
            known.append((k,n,m,q))
family=[(v['k'],v['index'],v['input'],v['output']) for v in search(2)['exact_hits']]
assert sorted(known)==sorted(family)
print('Independent direct triangular-index enumeration through eight input digits:',known)
