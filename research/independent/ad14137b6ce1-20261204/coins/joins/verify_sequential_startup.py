"""Replay fixed heights >=10 from previously checked h<=9 rooms and mask counts."""

import argparse
from fractions import Fraction as F
from math import comb,isqrt
import hashlib,json,subprocess,tempfile
from pathlib import Path
from functools import cache
from finite_height_seven import rooms
from finite_bins import histogram,dual_bound
from low_prefix_windows import low_price
from wide_bin_moments import moments

HERE=Path(__file__).resolve().parent


def starting_rooms():
    ret=rooms()
    improved=json.loads((HERE.parent/'lower-tail/separated-lower-rooms.json').read_bytes())['room']
    for q,t in improved.items():
        q=int(q)
        if q in ret:
            for j,v in t.items():
                j=int(j);ret[q][j]=min(ret[q].get(j,F(9)),F(v))
    raw=json.loads((HERE.parent/'archive/resume-basis/height3-exact-rooms.json').read_bytes())['room']
    for j,v in raw.items():
        j=int(j);ret[3][j]=min(ret[3].get(j,F(9)),F(v))
    old7=json.loads((HERE/'height-seven-receipt.json').read_bytes())['rooms']
    ret[7]={int(j):F(v['room']) for j,v in old7.items()}
    for fname in ('height-eight-receipt.json','height-nine-receipt.json'):
        for q,t in json.loads((HERE/fname).read_bytes())['rows'].items():
            q=int(q);r=ret.setdefault(q,{})
            for j,v in t.items():
                j=int(j);r[j]=min(r.get(j,F(9)),F(v['room']))
    return ret


def bridge_guard(q):
    if q<=6:return (0,1,2,7,8,15,19)[q]
    return (15*q+3)//4-5


def replay(stop, frozen):
    R=starting_rooms();out={}
    def lower(q,j):
        if q<=2:return F(0)
        d=R[q]
        v=d[min(j,max(d))] if j>=min(d) else F(9)
        return min(v,F(3,64)) if q*64<=7*j else v
    with tempfile.TemporaryDirectory() as tmp:
        executable=Path(tmp)/'counter'
        subprocess.run(['g++','-std=c++17','-O3',str(HERE/'fast_prefix_bad.cpp'),'-o',str(executable)],check=True)
        for h in range(10,stop+1):
            m=h-1
            source=HERE/f'height-{h}-choices.json' if frozen else HERE/f'height-{h}-gates.json'
            raw=json.loads(source.read_bytes())
            rows = raw if frozen else list(raw['rooms'].values())
            seen={};future=F(3,64);smax=(64*h+6)//7
            P=subprocess.Popen([str(executable)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
            @cache
            def exact(caps):
                P.stdin.write(f'{m} {len(caps)} '+' '.join(f'{a} {b}' for a,b in caps)+'\n');P.stdin.flush()
                return int(P.stdout.readline())
            costsfile=HERE/f'packed-bad-budget-{m}.json'
            prior={r['width']:int(r['bad']) for r in json.loads(costsfile.read_bytes())['rows']}
            for ix,row in enumerate(rows):
                s=row['s'];assert s==smax-ix-1
                phase=max(lower(q,s-h+q+1) for q in range(3,h))
                tag=row['kind']
                if tag=='fingerprint':
                    C=sum((h-i)*comb(s,i) for i in range(h))
                    W=(4**(2*m+1)-1)//3+2*C**2+1
                    reserve=F(0);info={}
                else:
                    l=row['l'];w=row['w'];W=int(row.get('W',0)) or (1<<w)
                    if tag=='allcaps':
                        reserve=max(lower(q,s-l+q-1) for q in range(3,h))+F(1<<(l+1),1<<s)
                        bad=prior[l]
                    elif tag=='separated':
                        reserve=max(lower(q,s-l+2*(q-1)) for q in range(3,h))+F(4*(1<<l),3*(1<<s))
                        bad=prior[l]
                    elif tag=='bridge':
                        assert l<(15*h+3)//4-5
                        reserve=F(3*(1<<l),2*(1<<s))+max((lower(q,s-l+bridge_guard(q)) for q in range(3,h) if bridge_guard(q)<=l),default=F(0))
                        bad=0
                    else:
                        assert tag=='prefix'; reserve=F(row['reserve']);caps=[]
                        for e in range(l-1,-1,-1):
                            ab=[]
                            for add in (1,0):
                                cost=F(1<<(l+add),1<<s);top=0
                                for q in range(1,h):
                                    if q>s-e or (q>2 and cost+lower(q,s-e)>=reserve):break
                                    top=q
                                ab.append(top)
                            caps.append(tuple(ab))
                        bad=exact(tuple(caps))
                    base=max(future,phase,reserve)
                    upper=W
                    if w is not None:
                        assert W==1<<w
                        a,b=moments(s,m,l,w)
                        upper=min(a+isqrt(4*bad*b),dual_bound(histogram(s,m,l,w),bad))
                    if W<=1<<l:
                        upper=min(upper,low_price(s,m,l,W,base,bad))
                    assert upper<W,(h,s,bad,upper,W)
                    info={'upper':str(upper),'bad':str(bad)}
                future=F(W+(1<<h),1<<s)+max(future,phase,reserve)
                seen[s]={**row,**info,'room':str(future)}
            P.stdin.close();P.wait();assert P.returncode==0
            assert len(seen)==smax-3*h-1 and future<F(98,100),(h,min(seen),float(future))
            R[h]={j:F(row['room']) for j,row in seen.items()}
            out[h]=seen
            print(h,len(seen),str(future),float(future),flush=True)
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('through',type=int);p.add_argument('--discovery',action='store_true');a=p.parse_args()
    result=replay(a.through,not a.discovery)
    dest=HERE/f'sequential-startup-through-{a.through}.json'
    srcs=['verify_sequential_startup.py','../algebra/SLOPED_BRIDGE.md','../algebra/ONE_SIDED_BRIDGE.md','fast_prefix_bad.cpp','low_prefix_windows.py','wide_bin_moments.py','finite_bins.py','height-eight-receipt.json','height-nine-receipt.json','../lower-tail/separated-lower-rooms.json']
    srcs +=[f'height-{h}-choices.json' if not a.discovery else f'height-{h}-gates.json' for h in range(10,a.through+1)]
    dest.write_text(json.dumps({'scope':'fixed small-height corridor verification','root_solved':False,'lean_certificate':False,'rows':result,'input_sha256':{p:hashlib.sha256((HERE/p).read_bytes()).hexdigest() for p in srcs}},indent=2)+'\n')
