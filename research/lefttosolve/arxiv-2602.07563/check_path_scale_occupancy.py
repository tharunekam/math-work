"""Check the sharp near-unit scale occupancy count from the actual queue graph."""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json
def board(k,m,n):
    alpha={(i,d):F(m*n*(i-d),k*(n-k+i)*(m-d))
           for i in range(1,k+1) for d in range(i)}
    thresholds=sorted({F(0),F(1)}|{1-a for a in alpha.values()})
    # Test every jump and every intervening open interval.
    yy=sorted(set(thresholds)|{(a+b)/2 for a,b in zip(thresholds,thresholds[1:])})
    checks=[]
    for y in yy:
        v={}
        for i in range(1,k+1):
            for d in range(i+1):
                incoming=[v[t] for t in [(i-1,d),(i,d-1)] if t in v]
                if (i,d)==(1,0):incoming.append(0)
                v[i,d]=max(incoming)+int(d<i and 1-alpha[i,d]<=y)
        def B(dim):return min(k-1,(k*dim*y/(dim-k+k*y)).__floor__())
        maxcount=1+B(m)+B(n)
        assert v[k,k]==maxcount
        assert maxcount<=1+k*(F(m,m-k)+F(n,n-k))*y
        checks.append([str(y),maxcount])
    return dict(k=k,m=m,n=n,threshold_and_midpoint_checks=len(yy),
        counts_sha256=hashlib.sha256(json.dumps(checks,separators=(',',':')).encode()).hexdigest())
def main():
    rows=[board(k,m,n) for k in [2,3,4,5,7,10,13]
        for m,n in [(k+1,k+1),(k+1,3*k),(2*k,2*k),(3*k+1,5*k+2)]]
    out=dict(boards=len(rows),comparisons=sum(r['threshold_and_midpoint_checks'] for r in rows),rows=rows)
    Path(__file__).with_name('PATH_SCALE_OCCUPANCY_CHECK.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['boards'],out['comparisons'],'exact path counts')
if __name__=='__main__':main()
