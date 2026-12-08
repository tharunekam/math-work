"""Compare the modular sieve with a direct integer-square oracle on real and planted coordinates."""
import argparse,itertools,json,math,subprocess
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from genus_two_intersections import sqrtq
from half_classes import registry

def run(binary,d,a,h,q):
    raw=subprocess.check_output([binary.resolve(),str(h),str(q),'25'],input=(' '.join(map(str,[0,d,*a]))+'\n').encode())
    return {(int(z.split()[2]),int(z.split()[3])) for z in raw.splitlines() if z.startswith(b'hit ')},sha256(raw).hexdigest()
def brute(d,a,H,Q):
    rr=set()
    for q in range(1,Q+1):
        const=[(q*z)**2 for z in a]
        for h in range(-H,H+1):
            if not h or math.gcd(h,q)!=1:continue
            b=math.prod(h*d*d+x for x in const)
            if b>=0 and math.isqrt(b)**2==b:rr.add((h,q))
    return rr
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['base','binary','out']:p.add_argument('--'+k,type=Path,required=True)
    o=p.parse_args();B=json.loads(o.base.read_bytes());G=registry([o.base.parent/n for n,d in B['sources']]);controls=[]
    for i in [0,65,67,454,597]:
        g=G[i];c=[x*x for x in g['roots']];x=min(g['known']);roots=[sqrtq(x+b) for b in c];z=next(v for v in roots if v);rat=[s/z for s in roots];d=math.lcm(*(r.denominator for r in rat));a=[int(v*d) for v in rat]
        rr,dig=run(o.binary,d,a,768,16);truth=brute(d,a,768,16);assert truth==rr;controls.append([i,len(rr),dig])
    # Two observed nonbranch rational points are positive controls in their recorded chart coordinates.
    for h,q,origin,sc in [(-524,11,65,F(1728896400)),(-121,1,67,F(254016))]:
        g=G[origin];c=[x*x for x in g['roots']];r=F(1524978000) if origin==65 else F(0);aa=[sqrtq((r+x)/sc) for x in c];d=math.lcm(*(v.denominator for v in aa));a=[int(v*d) for v in aa]
        rr,dig=run(o.binary,d,a,768,16);assert rr==brute(d,a,768,16) and (h,q) in rr;controls.append([origin,len(rr),dig])
    o.out.write_text(json.dumps(dict(independently_checked_coordinates=len(controls),controls=controls),indent=2)+'\n');print(controls)
if __name__=='__main__':main()
