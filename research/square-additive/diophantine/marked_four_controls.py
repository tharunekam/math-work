"""Plant a duplicate generator and verify every known short residual in the large-coefficient shell."""
import argparse,itertools,json,subprocess
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from genus_two_intersections import sqrtq
from half_classes import registry
from pade_exact import ev,monic
from marked_four import count_domains

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['base','binary','out']:ap.add_argument('--'+k,type=Path,required=True)
    o=ap.parse_args();B=json.loads(o.base.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']]);R=7;L=8;rows=[]
    branches=[i for i,v in B['live']];ids=[0,597,1256,branches[0]]
    for i in ids:
        g=G[i];c=[F(x*x) for x in g['roots']];t=sorted(g['known'],key=lambda z:(-z not in c,z));br=-t[0] in c
        dup=1 if br else 0;t[-1]=t[dup];f=monic([-x for x in c]);marks=[(z,sqrtq(ev(f,z))) for z in t];wire=(' '.join(map(str,[i,*c,*[w for k in marks for w in k]]))+'\n').encode()
        raw=subprocess.check_output([o.binary.resolve(),str(R),'7',str(L)],input=wire)
        hits={tuple(map(int,a.split()[2:])) for a in raw.splitlines() if a.startswith(b'candidate ')};actual=int(raw.splitlines()[-1].split()[2])
        required=set();total=0
        for z in itertools.product(range(2) if br else range(-R,R+1),range(-R,R+1),range(-R,R+1),range(R+1)):
            if sum(map(abs,z))<=L:continue
            if not z[3] and next((a for a in reversed(z[:3][int(br):]) if a),0)<=0:continue
            total+=1;effective=list(z[:3]);effective[dup]+=z[3]
            if sum(map(abs,effective))<=2:required.add(z)
        assert required and required<=hits and actual==total==count_domains(R,L,br);rows.append([i,br,total,len(required),len(hits),sha256(raw).hexdigest()])
    o.out.write_text(json.dumps(dict(radius=R,skip_l1=L,records=rows,expected_returns=sum(z[3] for z in rows)),indent=2)+'\n');print(rows)
if __name__=='__main__':main()
