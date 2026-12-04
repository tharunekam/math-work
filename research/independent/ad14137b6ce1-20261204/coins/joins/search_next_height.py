"""Search arbitrary next fixed height using existing lower room receipts.
This search is exploratory. Independently replay chosen rows before use.
"""
import argparse,json,subprocess
from functools import cache
from fractions import Fraction as F
from math import comb,isqrt
from pathlib import Path

from finite_height_seven import rooms
from finite_bins import histogram,dual_bound
from wide_bin_moments import moments
HERE=Path(__file__).resolve().parent


def lower_tables(h):
    ret=rooms()
    raw=json.loads((HERE.parent/'archive/resume-basis/height3-exact-rooms.json').read_bytes())['room']
    ret[3].update({int(k):F(v) for k,v in raw.items()})
    tighter=json.loads((HERE.parent/'lower-tail/separated-lower-rooms.json').read_bytes())['room']
    for q,table in tighter.items():
        q=int(q)
        if q in ret:
            for k,v in table.items():
                k=int(k);ret[q][k]=min(ret[q].get(k,F(9)),F(v))
    for q in range(7,h):
        p=HERE/('height-seven-receipt.json' if q==7 else f'height-{q}-gates.json')
        raw=json.loads(p.read_bytes())['rooms']
        ret[q]={int(k):F(v['room']) for k,v in raw.items()}
        extra=HERE/f'height-{q}-gates.json'
        if extra.exists():
            for k,v in json.loads(extra.read_bytes())['rooms'].items():
                k=int(k);ret[q][k]=min(ret[q].get(k,F(9)),F(v['room']))
    return ret


def main():
    ap=argparse.ArgumentParser();ap.add_argument('h',type=int);ap.add_argument('--prefix',action='store_true');args=ap.parse_args()
    h=args.h;m=h-1;R=lower_tables(h)
    pipe=subprocess.Popen(['/tmp/coin-prefix-bad'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    @cache
    def lower(q,j):
        if q<=2:return F(0)
        r=R[q]
        old=r[min(j,max(r))] if j>=min(r) else F(9)
        return min(old,F(3,64)) if 64*q<=7*j else old
    budfile=HERE/f'packed-bad-budget-{m}.json'
    if not budfile.exists():budfile=HERE/f'exact-bad-budget-{m}.json'
    available={v['width']:int(v['bad']) for v in json.loads(budfile.read_bytes())['rows']}
    @cache
    def cap(j,price,reserve):
        for q in range(1,m+1):
            if q>j or q>2 and price+lower(q,j)>=reserve:return q-1
        return m
    @cache
    def constrained(caps):
        pipe.stdin.write(f'{m} {len(caps)} '+' '.join(f'{a} {b}' for a,b in caps)+'\n');pipe.stdin.flush()
        return int(pipe.stdout.readline())
    @cache
    def pay(s,l,w,bad):
        a,b=moments(s,m,l,w)
        if a>=1<<w:return a
        val=a+isqrt(4*bad*b)
        if val>=1<<w:
            xs=histogram(s,m,l,w)
            if sum(k*n for k,n in xs.items())<1<<w:
                val=min(val,dual_bound(xs,bad))
        return val
    result={}
    limit=(64*h+6)//7
    future=F(3,64)
    for s in range(limit-1,3*h,-1):
        phase=max(lower(q,s-h+q+1) for q in range(3,h))
        M=sum((h-i)*comb(s,i) for i in range(m+1))
        W=(4**(2*m+1)-1)//3+2*M*M+1
        best=min(F(1001,1000),max(future,phase)+F(W+(1<<h),1<<s))
        row={'s':s,'kind':'fingerprint','W':str(W)} if best<F(1001,1000) else None
        for l in range(max(4,min(3*m,s-18)),min(5*m+4,s)):
            if l not in available:continue
            if l+1>=s:continue
            # For any q-digit prefix of either sign, the lowest occupied
            # position is <= l−q+1.
            rp=max(lower(q,s-l+q-1) for q in range(3,h))+F(1<<(l+1),1<<s)
            options=[(rp,None)]
            if args.prefix and s-l<2*h+2 and l<=61:
                # Reuse results across equal cap profiles at successive reserves.
                options.extend((F(t,100),True) for t in range(50,101))
            seen=set()
            for residue,is_prefix in options:
                base=max(future,phase,residue)
                if base>=best:continue
                if is_prefix:
                    caps=tuple((cap(s-e,F(1<<(l+1),1<<s),residue),cap(s-e,F(1<<l,1<<s),residue)) for e in range(l-1,-1,-1))
                    if min(caps[-1])<m-2 or caps in seen:continue
                    seen.add(caps)
                    bad=constrained(caps)
                else:bad=available[l]
                for w in range(max(1,s-30),s):
                    value=base+F((1<<w)+(1<<h),1<<s)
                    if value>=best:break
                    bound=pay(s,l,w,bad)
                    if bound>=1<<w:continue
                    best=value; row={'s':s,'kind':'prefix' if is_prefix else 'allcaps','l':l,'w':w,'bad':bad,'bound':str(bound),'reserve':str(residue)}
                    break
        if row is None:break
        row['room']=str(best);result[s]=row;future=best
        print(h,s,round(float(best),8),row['kind'],row.get('l'),row.get('w'),flush=True)
        (HERE/f'height-{h}-gates.json').write_text(json.dumps({'scope':'exploratory fixed-height gate choices','rooms':result},indent=2)+'\n')
    pipe.stdin.close();pipe.wait()

if __name__=='__main__':main()
