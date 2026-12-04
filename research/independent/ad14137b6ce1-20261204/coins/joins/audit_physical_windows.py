"""Direct physical-center capacities and exact small chord-price optima."""
from collections import Counter
from fractions import Fraction as Q
from chord_price import cover,data
from low_prefix_windows import low_hist,g

def actual(s,m,l,W,base):
    B=1<<s;D=1<<l
    E=[v for v in range((m+1)*B) if v//B+(v%B).bit_count()<=m]
    prefix=[0]*(max(E)+2)
    for v in E:prefix[v+1]=1
    for j in range(1,len(prefix)):prefix[j]+=prefix[j-1]
    def val(x):
        return prefix[min(len(prefix)-1,max(0,x+W))]-prefix[min(len(prefix)-1,max(0,x))]
    jmax=int((3-base)*(1<<(s-l)))
    return [max(val(x) for x in range(j*D,(j+1)*D))
            for j in range(-((W+D-1)//D),jmax+1)]

low=wide=price=0
for s in range(3,8):
    for l in range(1,s):
        D=1<<l
        for m in range(1,5):
            for W in sorted({1,D//2,D-1,D}):
                for base in (Q(0),Q(17,32),Q(97,100),Q(1)):
                    vals=sorted(actual(s,m,l,W,base),reverse=True)
                    h=low_hist(s,m,l,W,base)
                    cap=sorted(h.elements(),reverse=True)
                    vals=[x for x in vals if x];cap=[x for x in cap if x]
                    assert len(vals)<=len(cap) and all(a<=b for a,b in zip(vals,cap))
                    low+=1
            for w in range(l,s):
                W=1<<w
                vals=actual(s,m,l,W,Q(0))[:-1]
                R,rows,S1,S2=data(s,m,l,w)
                assert S1>=sum(vals) and S2>=sum(x*x for x in vals)
                wide+=1
                # Occupancy upper bound for each bad, via exact integer knapsack.
                for bad in (0,1,3):
                    K=2*bad
                    best=[0]*(K+1)
                    for b in vals:
                        best=[max(best[k-j*(j-1)//2]+j*b for j in range(1,K+3)
                                  if j*(j-1)//2<=k) for k in range(K+1)]
                    assert best[-1]<=cover(s,m,l,w,bad)[0]
                    price+=1
print('physical histograms',low,'wide moments',wide,'price comparisons',price)
