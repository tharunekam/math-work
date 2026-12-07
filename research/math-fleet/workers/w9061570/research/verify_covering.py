"""Replay permanent composite covers with integer powers and residue classes."""
import argparse,csv,json
from pathlib import Path
from math import isqrt,lcm

def main():
    ap=argparse.ArgumentParser();ap.add_argument('families',type=Path);ap.add_argument('covers',type=Path);a=ap.parse_args()
    rows={int(r['F']):tuple(int(r[k]) for k in ['C','first_length','period']) for r in csv.DictReader(a.families.open())}
    used=set();count=multi=0
    for line in a.covers.read_text().splitlines():
        f,cert=json.loads(line);assert f in rows and f not in used
        used.add(f);c,l,u=rows[f];d=f-10;mod=1
        for p,r,h in cert:
            assert p>=2 and all(p%k for k in range(2,isqrt(p)+1))
            assert 0<=r<h and 10**min(l-1,12)>p
            # The proper factor statement is valid even when p divides d.
            assert (10*c*pow(10,l+u*r,d*p)+1)%(d*p)==0
            assert (10*c*pow(10,l+u*r,d*p)*(pow(10,u*h,d*p)-1))%(d*p)==0
            mod=lcm(mod,h)
        assert mod<=2520 and all(any(t%h==r for p,r,h in cert) for t in range(mod))
        if len(cert)>1:multi+=1
        else:count+=1
    print(json.dumps({'input_families':len(rows),'single_prime_uniform_exclusions':count,
                      'finite_cover_uniform_exclusions':multi,'remaining':len(rows)-len(used)},sort_keys=True))
if __name__=='__main__':main()
