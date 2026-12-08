"""Manufactured six-prime positive controls for both parity branches and shared gap primes."""
import argparse
import json
import math
import subprocess
from fractions import Fraction as F
from pathlib import Path


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bin',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args();qs=[3,5,7,11,13,17];q=math.prod(qs)
    records=[]
    for D,e,f,u in [(19,1,19,3*7*13),(12,3,1,3*7*13),(9,9,1,3*5*13*17),(28,1,7,3*5*11)]:
        v=q//u;scale=1 if D%4==0 else 2
        assert e*f==(D//4 if scale==1 else D)
        n=abs(f*v*v-e*u*u)//scale
        assert math.gcd(n,q)==1 and math.isqrt(n*n+D*q*q)**2==n*n+D*q*q
        # Include negative labels and denominators divisible by two of the sieve primes.
        input_vals=[]
        for j,m in [(1,31),(-2,37),(3,1)]:
            numerator=(m*n+j)**2-(m*n)**2; den=m*q
            assert F(n,q)**2+F(numerator,den**2)==F(m*n+j,den)**2
            input_vals.extend([str(numerator),str(den)])
        source=' '.join(['0',str(D),*input_vals])+'\n'
        out=subprocess.run([a.bin.resolve(),'6','6',*map(str,qs)],input=source,text=True,
                           capture_output=True,check=True)
        hits=[tuple(map(int,line.split()[2:])) for line in out.stdout.splitlines() if line.startswith('hit ')]
        assert (n,q) in hits
        records.append(dict(gap=D,expected_root=[n,q],chart=source.strip(),hits=hits))
    a.out.write_text(json.dumps(records,indent=2)+'\n')
    print(len(records),'independent positive controls recovered')

if __name__=='__main__':main()
