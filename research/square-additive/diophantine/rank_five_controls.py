"""Plant a dependent fifth generator and independently enumerate every guaranteed two-point return."""
import argparse,itertools,json,subprocess
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from genus_two_intersections import sqrtq
from half_classes import registry
from half_group_search import ONE,group_add,neg,point
from pade_exact import ev,monic

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ['base','binary','rank','out']:cli.add_argument('--'+k,type=Path,required=True)
    o=cli.parse_args();B=json.loads(o.base.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']]);R=4;data=[]
    for row in json.loads(o.rank.read_bytes())['rows']:
        i=row['chart'];g=G[i];c=[F(x*x) for x in g['roots']];ts=sorted(g['known']);f=monic([-x for x in c]);pts=[(t,sqrtq(ev(f,t))) for t in ts];pts.append(pts[0])
        found=[]
        for inner in [0,2]:
            wire=(' '.join(map(str,[i,*c,*[v for x in pts for v in x]]))+'\n').encode()
            raw=subprocess.check_output([o.binary.resolve(),str(R),'7',str(inner)],input=wire)
            hits={tuple(map(int,ln.split()[2:])) for ln in raw.splitlines() if ln.startswith(b'hit ')}
            required=set()
            for w in itertools.product(range(-2,3),repeat=4):
                if sum(map(abs,w))>2:continue
                for e in range(1,R+1):
                    u=(w[0]-2*e,*w[1:],e)
                    if max(map(abs,u))<=R and max(map(abs,u))>inner:required.add(u)
            assert required and required<=hits
            for k in range(1,R+1):
                zero=(-2*k,0,0,0,k)
                if max(map(abs,zero))<=R and max(map(abs,zero))>inner:assert zero in hits
            found.append(dict(inner=inner,guaranteed=len(required),native_survivors=len(hits),stream_sha256=sha256(raw).hexdigest()))
        data.append([i,found])
    out=dict(radius=R,primes=7,charts=data,verified_returns=sum(v['guaranteed'] for i,z in data for v in z));o.out.write_text(json.dumps(out,indent=2)+'\n');print(out['verified_returns'],flush=True)
if __name__=='__main__':main()
