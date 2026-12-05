"""Search actual triangular inputs in a remaining two-spike region."""
from math import isqrt
from pathlib import Path
import json,sys
from periodic import branches, cache, primes_to, viable, exact_word

def main(R=40,S=1200,W=64):
    period=60
    primes=[cache(p,period) for p in primes_to(2500) if pow(10,period,p)==1]
    branches_by_residue={}
    words=branches()
    candidates=0
    trials=0
    targets=0
    hits=[]
    powers=[1]
    for _ in range(2*S+W):
        powers.append(10*powers[-1])
    for r in range(2,R+1):
        x=powers[r]
        for s in range(2*r+1,S+1):
            y=powers[s]
            targets+=1
            key=r%period,s%period
            if key not in branches_by_residue:
                surviving=[]
                for u,a,sgn in words:
                    mask=viable(primes,period,r,s,u,a,sgn)
                    offsets=[w for w in range(2,W+1) if mask>>(w%period)&1]
                    if offsets:surviving.append((u,a,sgn,offsets))
                branches_by_residue[key]=surviving
            trials+=len(words)*(W-1)
            for u,a,sgn,offsets in branches_by_residue[key]:
                B=9-8*u+80*(sgn[0]*x+2*sgn[1]*x*x+sgn[2]*y+4*sgn[3]*x*y+2*sgn[4]*y*y)
                for w in offsets:
                    t2=B+8*a*powers[2*s+w]
                    candidates+=1
                    t=isqrt(t2)
                    if t*t!=t2:
                        continue
                    m,check=exact_word(r,s,w,u,a,sgn)
                    assert t2==check and t%6==3
                    n=(t//3-1)//2
                    assert m==n*(n+1)//2
                    hits.append({'r':r,'s':s,'w':w,'n':str(n),'m':str(m)})
    result={'ranges':{'r_inclusive':[2,R],'s_inclusive':['2r+1',S],'w_inclusive':[2,W]},
            'distinct_targets':targets,'branches_per_target':len(words),'products_tested':trials,
            'surviving_integer_square_tests':candidates,'exact_inputs':hits}
    print(json.dumps(result,indent=2),flush=True)
if __name__=='__main__':main(*(int(x) for x in sys.argv[1:]))
