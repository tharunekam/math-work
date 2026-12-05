"""Look for five-point families avoiding every assignment on a finite base of primes."""
from pathlib import Path
from itertools import combinations_with_replacement
from functools import lru_cache
from fractions import Fraction
from math import gcd,lcm
import argparse,sys,ctypes,json,subprocess

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--anchor',type=int,default=6);ap.add_argument('--separate-small-axes',action='store_true');ap.add_argument('bound',type=int);ap.add_argument('out',type=Path)
ap.add_argument('--triple-tools',type=Path,required=True);ap.add_argument('--library',type=Path,required=True)
ap.add_argument('--solver',type=Path,required=True);ap.add_argument('--samples',type=int,default=8192)
ap.add_argument('--rounds',type=int,default=24);ap.add_argument('--limit',type=int,default=40000)
a=ap.parse_args(); a.out.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(a.triple_tools.resolve()))
import peel
from plan import primes
from lift import cycle
lib=ctypes.CDLL(str(a.library.resolve()));lib.five_peak.argtypes=[ctypes.POINTER(ctypes.c_int)]+[ctypes.c_int]*4
@lru_cache(None)
def cost(p,d,D):
    f=cycle(p);n=len(f);v=(ctypes.c_int*n)(*f);h=lib.five_peak(v,n,p,n//d,D)
    assert 0<h<=d*d
    return Fraction(h,d*d)
peel.cost=cost
T={p:len(cycle(p)) for p in primes(a.bound) if p!=2}; L=lcm(6,*T.values())
blocks={}
for ell in primes(max(T.values())):
    v=L; move=1
    while v%ell==0:
        v//=ell;move*=ell
    allowed=a.anchor
    while allowed%ell==0 and move%ell==0:
        allowed//=ell;move//=ell
    if move>1:
        key=6 if ell in (2,3) and not a.separate_small_axes else ell
        blocks[key]=blocks.get(key,1)*move
assert a.anchor%6==0
assert L==gcd(L,a.anchor)*__import__('math').prod(blocks.values())
cache={};summaries=[]
for u,v in combinations_with_replacement(sorted(blocks),2):
    D=L//lcm(blocks[u],blocks[v]);reduction=peel.plan(D,T)
    core=tuple((p,D%T[p]) for p in reduction['core']);path=a.out/f'{u}_{v}.json'
    inp=a.out/'input.txt';inp.write_text(''.join(f'{p} {z}\n' for p,z in core))
    details=[]
    for par in (0,1):
        key=core,par
        if key not in cache:
            cmd=[str(a.solver.resolve()),str(a.samples),str(par),'47',str(inp),'100000000',str(a.rounds),str(a.limit)]
            r=subprocess.run(cmd,capture_output=True,text=True)
            cache[key]=r.stdout.strip() if r.returncode==0 else 'unfinished: '+r.stderr.strip()
        details.append(cache[key]);print(u,v,par,details[-1],flush=True)
    packet={'removed_blocks':[u,v],'stride':D,'base':a.bound,'reduction':reduction,'parity_searches':details}
    path.write_text(json.dumps(packet,separators=(',',':'))+'\n');summaries.append(packet)
(a.out/'index.json').write_text(json.dumps({'base':a.bound,'anchor':a.anchor,'separate_small_axes':a.separate_small_axes,'period_lcm':L,'blocks':blocks,'families':len(summaries),'distinct_searches':len(cache),'all_closed':all('cover=0' in r for j in summaries for r in j['parity_searches'])},indent=2)+'\n')
