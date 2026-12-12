from math import gcd,prod
from collections import Counter
from pathlib import Path
import json

def main():
    data=json.loads(Path(__file__).with_name('stars.json').read_text())
    out=[]
    for s in data['stars']:
        a,b=s['a'];r=s['r'];M=s['M'];rows=[(a*a-b*b,2*a*b,r)]+[tuple(v) for pair in s['pairs'] for v in pair]
        Q=prod(z[2] for z in rows)
        assert all(gcd(x[2],y[2])==1 for i,x in enumerate(rows) for y in rows[i+1:])
        results=[]
        for control in [False,True]:
            R=list(rows)
            if control:
                x,y,q=R[1];R[1]=(-y,x,q)
            W=[(x*(Q//q),y*(Q//q)) for x,y,q in R]
            points=[(sum(x for i,(x,y) in enumerate(W) if j>>i&1),sum(y for i,(x,y) in enumerate(W) if j>>i&1)) for j in range(32)]
            assert len(set(points))==32
            A=[j for j in range(32) if j.bit_count()%2==0];B=[j for j in range(32) if j.bit_count()%2]
            D={}; pin={j:Counter() for j in range(32)}; gd=0
            for i in A:
                for j in B:
                    x=points[i][0]-points[j][0];y=points[i][1]-points[j][1];d=x*x+y*y
                    assert d>0 and d%Q==0;d//=Q
                    gd=gcd(gd,d);D[i,j]=d;pin[i][d]+=1;pin[j][d]+=1
            assert gd==1
            sel1=D[0,7];sel2=D[0,25]
            if not control:assert sel1==sel2==Q//r*M
            results.append(dict(control=control,K=len(set(D.values())),minPin=min(map(len,pin.values())),maxPin=max(map(len,pin.values())),selected_equal=sel1==sel2,selected_label=str(sel1),selected_label_fiber=pin[0][sel1],primitive=True,nonunit_pins=sum(any(k!=Q and v>1 for k,v in c.items()) for c in pin.values())))
        out.append(dict(r=r,M=M,results=results))
    print(json.dumps({'configurations':2*len(out),'complete_edges':512*len(out),'stars':out},indent=2))
if __name__=='__main__':main()
