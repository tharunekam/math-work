"""Search prefix-protected masks under a rational room charge."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from math import isqrt
import argparse, json, subprocess
from finite_bins import histogram,dual_bound
from finite_height_seven import rooms
from wide_bin_moments import moments

RS=rooms()
def room(q, j):
    if q<=2:return F(0)
    a=RS[q]
    if j<min(a):return F(9)
    v=a[min(j,max(a))]
    return min(v,F(3,64)) if 64*q<=7*j else v

def cap_safe(qmax, j, overhead, reserve):
    for q in range(1,qmax+1):
        if q>j or room(q,j)+overhead>=reserve:return q-1
    return qmax

class PrefixCounter:
    def __init__(self):
        self.pipe=subprocess.Popen(['/tmp/coin-prefix-bad'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    @cache
    def get(self, caps):
        self.pipe.stdin.write(f'6 {len(caps)} ' + ' '.join(f'{p} {n}' for p,n in caps)+'\n');self.pipe.stdin.flush()
        return int(self.pipe.stdout.readline())

@cache
def payment_bound(s,l,w,bad):
    x,y=moments(s,6,l,w)
    if x>=1<<w:return x
    direct=x+isqrt(4*bad*y)
    hist=histogram(s,6,l,w)
    if sum(a*b for a,b in hist.items())<1<<w:
        return min(direct,dual_bound(hist,bad))
    return direct

def search():
    parser=argparse.ArgumentParser();parser.add_argument('--start',type=int,default=35)
    parser.add_argument('--end',type=int,default=22)
    args=parser.parse_args()
    old=json.loads(Path(__file__).with_name('finite-height-seven.json').read_bytes())['rows']
    out={row['s']:row for row in old}
    counter=PrefixCounter()
    for s in range(args.start,args.end-1,-1):
        future=F(out[s+1]['room'])
        best=(F(out[s]['room']),out[s]) if s in out else (F(101,100),None)
        for l in range(max(4,s-18),s):
            for k in range(630,1001,10):
                reserve=F(k,1000)
                base=max(future,reserve,max(room(q,s-6+q) for q in range(3,7)))
                if base>=best[0]:continue
                caps=tuple((cap_safe(6,s-e,F(1<<(l+1),1<<s),reserve),
                            cap_safe(6,s-e,F(1<<l,1<<s),reserve)) for e in range(l-1,-1,-1))
                if min(caps[-1])<4:continue
                bad=counter.get(caps)
                for w in range(max(3,s-17),s):
                    r=base+F((1<<w)+128,1<<s)
                    if r>=best[0]:break
                    bound=payment_bound(s,l,w,bad)
                    if bound>=1<<w:continue
                    best=r,dict(s=s,l=l,w=w,reserve=str(reserve),bad=bad,bound=str(bound),room=str(r),caps=caps)
                    break
        if best[1] is None:break
        out[s]=best[1]
        print(s,float(best[0]),best[1]['l'],best[1]['w'],best[1].get('reserve'),best[1]['bad'],flush=True)
    counter.pipe.stdin.close();counter.pipe.wait()
    Path(__file__).with_name('h7-prefix-probe.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':search()
