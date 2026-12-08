"""Generate exact Pythagorean directions with both legs smooth to a selected prime."""
import argparse
from hashlib import sha256
import json,math
from pathlib import Path

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--height',type=int,required=True);p.add_argument('--prime',type=int,required=True);p.add_argument('--out',type=Path,required=True)
    o=p.parse_args();H=o.height;ps=[p for p in range(2,o.prime+1) if all(p%k for k in range(2,math.isqrt(p)+1))]
    assert ps[-1]==o.prime
    smooth=[1]
    for p in ps:
        for base in smooth[:]:
            x=p*base
            while x<=2*H:smooth.append(x);x*=p
    sv=set(smooth);vs=sorted(z for z in sv if z<=H);entries=[];large=0
    for i,m in enumerate(vs):
        for n in vs[:i]:
            if not (m+n)%2 or m+n not in sv or m-n not in sv or math.gcd(m,n)!=1:continue
            a,b=sorted(((m-n)*(m+n),2*m*n))
            assert math.gcd(a,b)==1 and math.isqrt(a*a+b*b)**2==a*a+b*b and b<=2100000000
            entries.append((b,a));large+=m>600
    assert len(set(entries))==len(entries)
    out=''.join(f'{b} {a}\n' for b,a in entries).encode()
    Path(str(o.out)+'.in').write_bytes(out)
    st=dict(height=H,prime=o.prime,directions=len(entries),above_euclid_600=large,sha256=sha256(out).hexdigest())
    Path(str(o.out)+'.input.json').write_text(json.dumps(st)+'\n');print(st)
if __name__=='__main__':main()
