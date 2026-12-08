"""Cross-check mixed local searches against an exact law on deliberately dependent generators."""
import argparse,itertools,json,subprocess
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from genus_two_intersections import sqrtq
from half_classes import half,registry
from half_relation_audit import function_for
from pade_exact import divide,ev,monic

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['base','binary','relations','out']:ap.add_argument('--'+k,type=Path,required=True)
    o=ap.parse_args();B=json.loads(o.base.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']]);rows=[];certs=[];R=2
    for i,m in [(497,1),(676,2),(1204,3),(454,2)]:
        g=G[i];c=[F(a*a) for a in g['roots']];ts=sorted(g['known'],key=lambda t:(-t not in c,t));br=-ts[0] in c;f=monic([-x for x in c]);ii=[(int(br)+j)%4 for j in range(m)];xx=ts+[ts[j] for j in ii];pts=[(t,sqrtq(ev(f,t))) for t in xx];wire=(' '.join(map(str,[0,len(xx),*c,*[w for k in pts for w in k]]))+'\n').encode();raw=subprocess.check_output([o.binary.resolve(),str(R),'8'],input=wire)
        hits={tuple(map(int,z.split()[2:])) for z in raw.splitlines() if z.startswith(b'candidate ')};expect=set()
        for z in itertools.product(range(2) if br else range(-R,R+1),*([range(-R,R+1)]*3),*([[a for a in range(-R,R+1) if a]]*(m-1)),range(1,R+1)):
            v=list(z[:4])
            for k,j in enumerate(ii):v[j]+=2*z[4+k]
            if sum(map(abs,v))<=2:expect.add(z)
        assert expect and expect<=hits;rows.append([i,m,len(expect),len(hits),sha256(raw).hexdigest()])
    for i,rt,ex,aux,tor in json.loads(o.relations.read_bytes())['certificates']:
        g=G[i];c=[F(n*n) for n in g['roots']];f=monic([-x for x in c]);ts=sorted(g['known']);items=[]
        for t,k in zip(ts,ex):
            if not k:continue
            u,v,_=half(t,c);items.append((u,divide(v,u)[1],k))
        r=F(rt);items.append(([-r,F(1)],[sqrtq(ev(f,r))],-1))
        for a,k in aux:
            t=F(a);items.append(([-t,F(1)],[sqrtq(ev(f,t))],k))
        for j in tor:items.append(([c[j],F(1)],[],1))
        N,A,V=function_for(f,items);certs.append([i,rt,N,list(map(str,A)),list(map(str,V))])
    o.out.write_text(json.dumps(dict(mixed_positive_checks=rows,required_returns=sum(z[2] for z in rows),independent_rational_functions=certs),separators=(',',':'))+'\n');print('required',sum(z[2] for z in rows),'functions',len(certs))
if __name__=='__main__':main()
