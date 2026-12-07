"""Sharpen the all-powerful cap by residues modulo 100 on the last decimal block."""
import json
from pathlib import Path
from fractions import Fraction as Q
from math import gcd
from powerful_width import decade_primes, is_prime, place

def allowed(mask,p,e):
    u=(p*place(e)+e)%100
    return all((u%v==0 if mask&bit else u%t!=0)for bit,t,v in [(1,2,4),(2,5,25)])

def solve():
    simple=json.loads(Path('powerful-width-bound.json').read_text())
    maxp=simple['greatest_prime_at_most'];size=simple['support_count_at_most']
    primes=[p for p in range(2,100)if is_prime(p)]
    # Substitution preserves digit width and final residue class modulo 10.
    for w in range(3,len(str(maxp))+1):
        counts={r:0 for r in [1,3,7,9]};p=10**(w-1)+1
        while p<=maxp and p<10**w and min(counts.values())<size:
            r=p%10
            if r in counts and counts[r]<size and is_prime(p):
                primes.append(p);counts[r]+=1
            p+=2
    frontier={(0,0):(Q(1),[])};best={}
    for p in primes:
        old=list(frontier.items())
        bit=1 if p==2 else 2 if p==5 else 0
        for (w,mask),(ratio,chosen)in old:
            newmask=mask|bit
            if newmask==3:continue
            for emin,emax in [(2,9),(10,99)]:
                opts=[emin]
                end=next((e for e in range(emin,emax+1)if allowed(newmask,p,e)),None)
                if end is not None and end!=emin: opts.append(end)
                for e in opts:
                    kw=w+len(str(p))+len(str(e))
                    amp=p*place(e)+e+1 if not chosen else place(p)*place(e)
                    v=ratio*Q(amp,p**e)
                    extend=(e==emin); eligible=(e==end and v>1)
                    if extend and (p<31 or v>1):
                        key=(kw,newmask)
                        if key not in frontier or v>frontier[key][0]:
                            frontier[key]=(v,chosen+[(p,e)])
                    if eligible and (newmask not in best or kw>best[newmask][0] or (kw==best[newmask][0]and v>best[newmask][1])):
                        best[newmask]=(kw,v,chosen+[(p,e)])
    out={str(mask):{'digits':w,'ratio':str(q),'extremal':xs}for mask,(w,q,xs)in best.items()}
    Path('powerful-width-residue.json').write_text(json.dumps(out,indent=2)+'\n')
    print({mask:row['digits']for mask,row in out.items()})
if __name__=='__main__':solve()
