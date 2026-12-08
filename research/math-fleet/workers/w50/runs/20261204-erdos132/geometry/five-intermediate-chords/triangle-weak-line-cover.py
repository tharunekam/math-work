"""Bound the board when every observer with three or more fresh spokes is
on a three-level pin bisector. The every-line occupancy bound is three.
"""
from itertools import combinations
from pathlib import Path
import json,runpy,sys
from flint import fmpz_poly
here=Path(__file__).resolve().parent
oldmod=runpy.run_path(str(here/'three-old-grade.py'))
core=oldmod['core']
P=fmpz_poly
def cover(root):
    src=json.loads((root/'old-axes-triangle.json').read_text())
    pins,D,h,k,norm=core['geometry']('triangle')
    template=list(core['combined_templates']('triangle',True))
    def direction(p,q):return k*(q[1]-p[1]),p[0]-q[0]
    directions=[direction(p,q) for p,q in combinations(pins,2)]
    axes=[]
    for dx,dy in directions:
        if not any(dx*b==dy*a for a,b in axes):axes.append((dx,dy))
    allowed=set(tuple(t['phase']) for t in src['exceptional'])
    for (a,b),(x,y) in combinations(axes,2):
        for f,_ in (a*y-b*x).factor()[1]:
            cs=tuple(map(int,f))
            if all(g%f for g in [D,*h,*(a-b for a,b in combinations(h,2))]):
                if core['boundary']['has_real_root'](cs):allowed.add(cs)
    def weak(f=None):
        zero=(lambda a:not a) if f is None else (lambda a:not (a%f))
        W=[]
        for x,y in axes:
            if any(zero(x*b-y*a) for a,b in W):continue
            levels=[]
            for a,b in pins:
                v=a*x+k*b*y
                if not any(zero(z-v) for z in levels):levels.append(v)
            if len(levels)<=3:W.append((x,y))
        return W
    W=weak()
    assert len(W)==3
    assert all(any(template[i][1][0]*y==template[i][1][1]*x for x,y in W) for i in src['generic'])
    generic=5+3*len(W)-sum(any(a*y==b*x for x,y in W) for a,b in pins)
    lookup={tuple(r['phase']):r['ids'] for r in src['exceptional']}
    grades=[]
    for phase in sorted(allowed):
        f=P(list(phase));W=weak(f)
        def isweak(a,b):return any(not ((a*y-b*x)%f) for x,y in W)
        occupied=sum(isweak(a,b) for a,b in pins)
        ids=[i for i in src['generic']+lookup.get(phase,[]) if all(g%f for g in template[i][3])]
        outs=[];kept=[]
        for i in ids:
            x,y,d=template[i][1]
            if isweak(x,y):continue
            if any(not ((x*v-a*d)%f) and not ((y*v-b*d)%f) for a,b,v in outs):continue
            outs.append((x,y,d));kept.append(i)
        upper=5+len(outs)
        p=None;u=None
        if upper-occupied+3*len(W)>=17:
            for prime in (1009,2017,2521,3373,7561,10009,15121,20161,65521,65537,131071,524287):
                from flint import nmod_poly
                for u0,_ in nmod_poly(list(phase),prime).roots():
                    u=int(u0);ev=lambda z:oldmod['eval_mod'](z,u,prime)
                    if not ev(D) or any(not ev(d) for _,_,d in outs):continue
                    points=[(ev(x),ev(y)) for x,y in pins]
                    points += [(ev(x)*pow(ev(d),-1,prime)%prime,ev(y)*pow(ev(d),-1,prime)%prime) for x,y,d in outs]
                    upper,_=oldmod['grade_positions'](points,5,k,prime);p=prime
                    break
                if p:break
        grades.append(dict(phase=phase,weak_axes=len(W),pins_on_weak=occupied,
                         off_axis_words=kept,prime=p,residue=u,outside_extra=upper-5,
                         board_upper=upper-occupied+3*len(W)))
    return dict(generic_upper=generic,grades=grades,residual=[r['phase'] for r in grades if r['board_upper']>=17])
if __name__=='__main__':print(json.dumps(cover(Path(sys.argv[1])),separators=(',',':')))
