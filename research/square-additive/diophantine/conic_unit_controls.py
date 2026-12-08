"""Test the finite-field conic-unit sieve against a full rational enumeration with a planted solution."""
import argparse,itertools,json,subprocess
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from transpose_search import rational_square

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--binary',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);o=ap.parse_args()
    d=F(37,13);v0=F(6,17);vs=[v0,F(7,11),F(23,13),F(19,25)]
    planted=(1,-1,2,1);b=2;h=2;ratios=[v0*v0/d,*[z/v0 for z in vs[1:]]]
    def X(code):
        v=v0
        for s,j in zip(ratios,code):v*=s**j
        return (v-d/v)**2/4
    x=X(planted);extra=[F(u*u)-x for u in (5,7,9)];data=[d,*extra,*vs];assert len({0,d,*extra})==5
    wire=('0 '+' '.join(map(str,data))+'\n').encode()
    out=[]
    for inner,dep in [(-1,-1),(1,1)]:
        coeff=[(bb,*e) for bb in range(h+1) for e in itertools.product(range(-b,b+1),repeat=3) if not (bb<=dep and max(map(abs,e))<=inner)]
        expected={z for z in coeff if all(rational_square(X(z)+v) for v in [0,d,*extra])}
        raw=subprocess.check_output([o.binary.resolve(),str(b),str(h),'28',str(inner),str(dep)],input=wire)
        hits={tuple(map(int,line.split()[2:])) for line in raw.decode().splitlines() if line.startswith('hit')}
        checked={z for z in hits if all(rational_square(X(z)+v) for v in [0,d,*extra])}
        assert planted in checked and expected==checked and hits<=set(coeff)
        out.append(dict(inner=inner,depth=dep,vectors=len(coeff),planted=planted,exact=len(expected),retained=len(hits),sha256=sha256(raw).hexdigest()))
    o.out.write_text(json.dumps(out,indent=2)+'\n');print(out)
if __name__=='__main__':main()
