"""Construct centered degree-eight candidates from the three upper output coefficients."""
from functools import lru_cache
from collections import Counter
from pathlib import Path
import sys,json,argparse
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'pell'))
from inverse_cubic import read_signed
from inverse_output import jumps

@lru_cache(maxsize=65536)
def back(b,hi):
    if b<0: return ()
    return tuple((lo,e) for lo in range(10) for h,e in jumps(b,lo) if h==hi)

def search(bound,terminal_limit):
    terms=[row for row in json.loads((ROOT/'fresh-positive/quintic-terminal-cache.json').read_text())['rows'] if row[1]<=terminal_limit]
    terminal_count=len(terms)
    assert all((9-r0*r0)//8%10==units for s0,r0,d0,units in terms)
    terms=[(s0,sign*r0,units,d0) for s0,r0,d0,units in terms for sign in (1,-1)]
    stats=Counter()
    hits=[]
    for d11,E12 in back(20,2):
        r4=-E12
        assert abs(r4)==20
        for s5 in range(1,bound+1):
            for d10,E11 in back(20*s5,d11):
                r3=-E11
                if r3%20 or not r3:continue
                for s4 in range(-bound,bound+1):
                    for d9,E10 in back(5*(s5*s5+4*s4),d10):
                        r2=-E10
                        if r2%20 or not r2:continue
                        for s3 in range(-bound,bound+1):
                            for d8,E9 in back(10*(2*s3+s4*s5),d9):
                                r1=-E9
                                if r1%20 or not r1:continue
                                stats['high']+=1
                                for s0,r0,units,d0 in terms:
                                    if (r0+r1+r2+r3+r4+4)%3: continue
                                    b1,d1=read_signed(-r0*r1//4,d0)
                                    s1,rem=divmod(b1,5*(2*s0+1))
                                    if rem:continue
                                    b2,d2=read_signed(-(r1*r1+2*r0*r2)//8,d1)
                                    s2,rem=divmod(b2-5*s1*s1,5*(2*s0+1))
                                    if rem:continue
                                    stats['both_ends']+=1
                                    R=[r0,r1,r2,r3,r4,0,0,0,4]
                                    S=[s0,s1,s2,s3,s4,s5,2]
                                    d=d2
                                    for j in range(3,9):
                                        E=-sum(R[i]*R[j-i] for i in range(j+1))//8
                                        val,d=read_signed(E,d)
                                        b=5*((S[j] if j<=6 else 0)+sum(S[i]*S[j-i] for i in range(max(0,j-6),min(j,6)+1)))
                                        if val!=b:break
                                        stats[f'degree_{j}']+=1
                                    else:
                                        if d==d8:hits.append((R,S))
    return {'bound':bound,'terminal_r0_max':terminal_limit,'positive_terminal_count':terminal_count,'stats':dict(stats),'hits':hits}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--bound',default=12,type=int)
    parser.add_argument('--terminal',default=1000,type=int)
    args=parser.parse_args()
    print(json.dumps(search(args.bound,args.terminal),indent=2))
