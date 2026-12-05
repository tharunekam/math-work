"""Replay the 44+46 partition certificates using integer arithmetic only."""
from pathlib import Path
import gzip,json,sys
from collections import Counter
D=Path(__file__).parent
sys.path.insert(0,str(D.parents[1]))
import bench
def replay(n, b, stem):
    meta=json.loads((D/(stem+'.json')).read_text())
    bank={int(i):v for i,v in meta['premises'].items()}
    bench.bounds=lambda _n, _typ:bank
    rows=bench.prepare(n,'provided')
    xs=json.loads(gzip.decompress((D/(stem+'.tree.json.gz')).read_bytes()))
    def check(t,yes,no,tot):
        if t[0]=='s':
            _,i,x,y=t
            assert 0<=i<n and ((yes|no)>>i)&1==0
            tot['splits']+=1
            check(x,yes|(1<<i),no,tot);check(y,yes,no|(1<<i),tot);return
        den,prices=(0,[(t[1],1)]) if t[0]=='c' else t[1:]
        assert type(den) is int and den>=0
        col=[0]*n;cost=0
        for j,k in prices:
            assert type(k) is int and k>0 and 0<=j<len(rows)
            m,w,q,a,d=rows[j];assert w-q==bank[w] and a+(w-1)*d<n
            cost+=k*(w-q)
            for p in range(a,a+w*d,d):col[p]+=k
        cost+=sum(max(0,den-x) for i,x in enumerate(col) if not no>>i&1)
        cost-=sum(max(0,x-den) for i,x in enumerate(col) if yes>>i&1)
        assert cost<(b+1)*den
        tot['leaves']+=1;tot['row_occurrences']+=len(prices)
    results=Counter();check(xs,0,0,results);return results
if __name__=='__main__':
 checked={k:replay(n,b,k) for n,b,k in [(44,23,'strong-44-23'),(46,24,'strong-46-24-with45')]}
 print(checked)
 (D/'partition47-receipt.json').write_text(json.dumps({'claim':'The disjoint intervals of lengths 44 and 46 have bounds 23 and 24. The numerical proof uses the small-bank rows and the width-45 bound as premises.','replay':'Separate exact-integer checker. The two new bounds have not run in Lean.','checked':checked},indent=2)+'\n')
