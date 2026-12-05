"""Independent small-order cross-check using general row normalization and direct integer determinants."""
import collections
import itertools
import sys

def det(a):
    a=[r[:] for r in a]
    prev=1
    for i in range(len(a)-1):
        row=next((j for j in range(i,len(a)) if a[j][i]),None)
        if row is None: return 0
        a[i],a[row]=a[row],a[i]
        pivot=a[i][i]
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                value,rem=divmod(a[j][k]*pivot-a[j][i]*a[i][k],prev)
                if rem: raise ValueError("inexact Bareiss step")
                a[j][k]=value
        prev=pivot
    return abs(a[-1][-1])

families=0
bins=collections.Counter()
for line in sys.stdin:
    labels=list(map(int,line.split()))
    h=len(labels)
    families+=1
    tops={a|b for a,b in itertools.combinations(labels,2) if (a^b).bit_count()==2}
    for selected in itertools.combinations(sorted(tops),h):
        m=[[0 if a&b!=a else (-1)**(a&((a^b)-1)).bit_count() for b in selected] for a in labels]
        if any(sum(map(abs,r))<2 for r in m):continue
        if max(sum(map(abs,c)) for c in zip(*m))<3:continue
        bins[det(m)]+=1
print("families",families,"histogram",dict(sorted(bins.items())))

