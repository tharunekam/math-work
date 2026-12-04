"""Make all normalized neutral-period entrance words from an original-label packet."""
from collections import defaultdict
from fractions import Fraction
import argparse,json
from pathlib import Path

def create(q,packet,f):
    groups=defaultdict(list)
    for a,b in packet:groups[-a-b].append((-a,-b))
    rows=defaultdict(list);M=0
    def mask(es):return sum((1<<(2*a))+(2<<(2*b)) for a,b in es)
    for es0 in groups.values():
        assert sum(Fraction(1,a-b) for a,b in es0)==0
        s=min(x for e in es0 for x in e);es=tuple((a-s,b-s) for a,b in es0);p=s%q;m=mask(es);rows[p].append((m,es))
        for j in range(-128//q-2,0):M|=m>>(2*(-p-j*q))
    x=0
    while M&3==3:x+=1;M>>=2
    init=(M,x%q);hist=[]
    while True:
        b=bool(M&1);ch=[(t,es) for t,es in rows[x%q] if t&(1<<b) and not t&M];assert len(ch)==1
        t,es=ch[0];old=x;m=M;M|=t
        while M&3==3:M>>=2;x+=1
        hist.append((m,es,x-old))
        if (M,x%q)==init:break
    assert sum(d for m,es,d in hist)==q
    for i,(m,es,d) in enumerate(hist):
        print(m&((1<<64)-1),m>>64,len(hist),file=f)
        for _,es,shift in hist[i:]+hist[:i]:print(len(es),shift,*(v for e in es for v in e),file=f)
    return [m for m,es,d in hist]
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('candidate');p.add_argument('output');a=p.parse_args();j=json.loads(Path(a.candidate).read_text());packet=j.get('packet') or j.get('arcs') or j.get('edges');q=j.get('period') or j.get('q') or len(packet)
 with open(a.output,'w') as f:ms=create(q,packet,f)
 print('masks',ms)
