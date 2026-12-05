"""Pair square-norm Pell projections using complete reduced norm classes."""
from math import prod,isqrt,gcd
from pathlib import Path
from itertools import combinations
import json,sys,time,subprocess
from sympy import factorint
from sympy.solvers.diophantine.diophantine import diop_DN
from integral_classes import kernel,mask,integer,root
from cover_classes import known_classes
from fast_project import fast_records
from special_fiber_rank import gp
sys.set_int_max_str_digits(0)
def data(t):
    r=next(s for s in map(json.loads,(root/'seed-ranks.jsonl').read_text().splitlines()) if s['t']==t)
    candidates=next(s for s in json.loads((root/'integral-classes.json').read_text()) if s['t']==t)
    pts=next(json.loads(f.read_text()) for f in root.glob('fiber-*-*-*.json') if json.loads(f.read_text())['t']==t)
    coeff=[1,12*t+7,12*t*t+19*t+8];S,sel=kernel(r);n=len(S);sub=known_classes(r['roots'],S,pts['points'])
    ds=[u['squarefree'] for u in candidates['classes']]
    if len(sub)==2**(pts['upper']+2):
        ds=[d for d in ds if mask(d[2]*coeff[1],S)+(mask(d[1]*coeff[2],S)<<n) in sub]
    return S,coeff,ds
def unit(D):
    script=f'w=quadunit({4*D});if(norm(w)<0,w=w^2);print(component(w,2)," ",component(w,3));\n'
    p=subprocess.run([str(gp),'-fq'],input=script,text=True,capture_output=True,check=True)
    E,F=map(int,p.stdout.split())
    if F<0:F=-F
    assert E>1 and F>0 and E*E-D*F*F==1
    return E,F
def make_leg(a,b,D,E,F):
    k=b-a;h=2*a*b;g=a+b;umax=isqrt(k*k*(E+1)//2)
    positive=set(fast_records(D,k,factorint(k),umax));seeds={(k,0)}
    for x,y in positive:
        assert x*x-D*y*y==k*k and x<=umax and y>0
        seeds.update([(x,y),(x,-y)])
    return dict(a=a,b=b,k=k,h=h,g=g,D=D,E=E,F=F,seeds=sorted(seeds))
def legs(t,all_selmer=False):
    S,abc,ds=data(t);recs=[];units={}
    if all_selmer:ds=[v['squarefree'] for v in next(s for s in json.loads((root/'integral-classes.json').read_text()) if s['t']==t)['classes']]
    for yy in ds:
        shortlist=[]
        for i,j in combinations(range(3),2):
            D=integer(mask(abc[i]*abc[j]*yy[3-i-j],S),S)
            if D==1:raise RuntimeError('square-discriminant leg needs a finite divisor enumeration')
            if D not in units:units[D]=unit(D)
            E,F=units[D];shortlist.append((E.bit_length(),D,i,j,E,F))
        shortest=sorted(shortlist)[:2]
        one=[make_leg(abc[i],abc[j],D,E,F) for _,D,i,j,E,F in shortest]
        assert one[0]['D']!=one[1]['D'] and one[0]['h']*one[1]['k']!=one[1]['h']*one[0]['k']
        print(t,yy,[(g['D'],g['E'].bit_length(),len(g['seeds'])) for g in one],flush=True)
        recs.append(dict(squarefree=yy,legs=one))
    (root/f'paired-legs-{t}{"-all" if all_selmer else ""}.json').write_text(json.dumps(recs,separators=(',',':'))+'\n')
if __name__=='__main__':legs(int(sys.argv[1]),len(sys.argv)>2 and sys.argv[2]=='all')
