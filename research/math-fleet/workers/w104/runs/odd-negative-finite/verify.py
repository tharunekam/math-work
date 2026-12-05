"""Replay unnormalized q-h derivatives in a binary quadratic extension."""
from collections import Counter
from pathlib import Path
import runpy,json,sys
P=Path(__file__).resolve().parent
V=runpy.run_path(str(P.parent/'odd-offsets-finite/verify.py'))
C=runpy.run_path(str(P/'cases.py'))
def make(src):
    rows=[];unresolved=[]
    for line in (src/'tags.txt').read_text().splitlines():
        m,h,low,seed,y,t1,t2,_=line.split()
        m,h,low=map(int,(m,h,low));seed,y,t1,t2=[int(i,16) for i in (seed,y,t1,t2)]
        q=1<<m;eta,tr,solve,D=V['field'](m,low)
        if h&(h+1)==0:
            assert tr(seed)==1 and tr(t1)==tr(t2)==0 and t1!=t2
            mod=C['v']['check_mod'](m,low)
            def invsquare(x):
                for _ in range(m-1):x=C['v']['mul'](x,x,mod)
                return x
            xs=[q+solve(seed^eta),invsquare(solve(t1)),invsquare(solve(t2))]
        else:
            assert tr(t1)==tr(t2)==1 and t1!=t2
            xs=[seed,q+solve(t1^eta),q+solve(t2^eta)]
        rows.append((m,h,low,eta,y,*xs))
    seen={(row[0],row[1]) for row in rows}
    dual=src/'dual.txt'
    if dual.exists():
        for line in dual.read_text().splitlines():
            sm,sh,sl,sy,ng,*raw=line.split()
            m,h,low=map(int,(sm,sh,sl));y=int(sy,16);ng=int(ng)
            if (m,h) in seen:continue
            eta,tr,solve,D=V['field'](m,low);mod=C['v']['check_mod'](m,low)
            ell=((h-1)&-(h-1)).bit_length()-1
            xs=[]
            for i,v in enumerate(raw):
                tag=int(v,16)
                if i<ng:
                    assert tr(tag)==0
                    z=solve(tag)
                    for _ in range((-ell)%m):z=C['v']['mul'](z,z,mod)
                else:
                    assert tr(tag)==1
                    z=(1<<m)+solve(tag^eta)
                xs.append(z)
            assert len(xs)==3
            rows.append((m,h,low,eta,y,*xs));seen.add((m,h))
    small={}
    smallpath=P/'small/raw-witnesses.txt'
    if smallpath.exists():
        for line in smallpath.read_text().splitlines():
            fields=line.split()
            row=tuple(map(int,fields[:8]));small[row[:2]]=row
    for line in (src/'missing.txt').read_text().splitlines():
        m,h,low=map(int,line.split());q=1<<m
        if (m,h) in seen:continue
        if (m,h) in small:
            rows.append(small[(m,h)]);continue
        if m>12:
            unresolved.append([m,h,low]);continue
        eta,tr,solve,D=V['field'](m,low);bins={}
        for x in range(0,q*q,2):
            y=D(x,q-h);arr=bins.setdefault(y,[]);arr.append(x)
            if len(arr)==3:
                rows.append((m,h,low,eta,y,*arr));break
        else:unresolved.append([m,h,low])
    (src/'witnesses.txt').write_text(''.join(' '.join(map(str,r))+'\n' for r in sorted(rows)))
    (src/'unresolved.json').write_text(json.dumps(unresolved)+'\n')
def verify(upper,src):
    registry={(m,h):t for m,h,t in C['cases'](upper)}
    need={k for k,v in registry.items() if v=='search'};got=set()
    for l in (src/'witnesses.txt').read_text().splitlines():
        m,h,low,eta,y,*xs=map(int,l.split());q=1<<m
        if h>upper:continue
        expected,tr,solve,D=V['field'](m,low)
        assert expected==eta and (m,h) in need-got
        pts={z for x in xs for z in (x,x^1)}
        assert len(pts)==6 and all(0<=z<q*q and D(z,q-h)==y for z in pts)
        got.add((m,h))
    return dict(maximum_odd_offset=upper,minimum_half_degree=6,positive_exponent_required=True,
                finite_cases=len(registry),class_counts=dict(Counter(registry.values())),
                verified_six_input_witnesses=len(got),checked_inputs=6*len(got),
                unresolved=sorted(need-got),named=[dict(m=m,h=h,d=(1<<m)-h,family=t) for (m,h),t in sorted(registry.items()) if t not in ('search','nonunit')])
if __name__=='__main__':
    upper=int(sys.argv[1]);src=Path(sys.argv[2])
    if '--build' in sys.argv:make(src)
    data=verify(upper,src)
    (src/'verified.json').write_text(json.dumps(data,indent=2)+'\n');print(json.dumps(data))
    if data['unresolved']:raise SystemExit(2)
