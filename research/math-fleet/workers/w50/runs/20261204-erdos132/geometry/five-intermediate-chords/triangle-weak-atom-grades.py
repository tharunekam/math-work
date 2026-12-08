"""Replay the nonrational weak-axis seed atoms at a split prime.

The seed-coordinate atom has degree at most two over the angular field.
All of its roots are retained in F_(p^2). Seven distinct marked nonzero
colors make finite reduction injective on any actual board, by the
five unaffected probes argument in OneMissingReduction/FivePinCoverage.
"""
from itertools import combinations
from pathlib import Path
import json,runpy,sys
from flint import fmpz_poly,nmod_poly
here=Path(__file__).resolve().parent
fixed=runpy.run_path(str(here/'calibrated-fixed-angles.py'))
pins_lib=runpy.run_path(str(here/'triangle-real-pencil.py'))
def grade(chart,row,field,atom):
    f=fmpz_poly(row['phasePolynomial']);scale=int(row['scale'])
    t=fmpz_poly([0,1]);pins,_,_,axes,D=pins_lib['pin_data'](t)
    dx,dy=axes[chart-20]
    for p in (1009,2017,2521,3373,7561,10009,15121,20161,65521,65537,131071,524287):
        if not int(f.leading_coefficient())%p or scale%p==0:continue
        for root,_ in nmod_poly(list(f),p).roots():
            u=int(root);val=lambda a:fixed['ev'](a,u,p)
            at=lambda a:fixed['ev']([int(c) for c in a],u*scale%p,p)
            if not val(f.derivative()) or not val(D) or at(field['f'])!=0:continue
            pts=[(val(a),val(b)) for a,b in pins]
            if any(((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))%p==0 for a,b,c in combinations(pts,3)):continue
            co=[at(c) for c in atom['p']]
            if not co[-1]:continue
            K=fixed['Residue'](p)
            if len(co)==2:roots=[-co[0]*pow(co[1],-1,p)%p]
            elif len(co)==3:
                if (co[1]*co[1]-4*co[0]*co[2])%p==0:continue
                roots=K.roots(co[2],co[1],co[0])
            else:raise ValueError('unexpected atom degree')
            grades=[]
            def dist(a,b):
                return K.add(K.square(K.sub(a[0],b[0])),K.scale(K.square(K.sub(a[1],b[1])),3))
            for v in roots:
                seed=(K.scale(v,val(dx)),K.scale(v,val(dy)))
                hues=sorted({dist(a,b) for a,b in combinations(pts+[seed],2)})
                if len(hues)!=7 or 0 in hues or dist(seed,(0,0))==val(D*D):break
                g=fixed['board_grade'](pts,seed,hues,3,K)
                if g is None or any(b<2 for a,b,c in g['large']):break
                grades.append(dict(root=v,**g))
            else:
                return dict(phase=row['phasePolynomial'],scale=scale,atom=atom['p'],prime=p,residue=u,grades=grades)
    return dict(phase=row['phasePolynomial'],atom=atom['p'],pending=True)

def run(path):
    d=json.loads(path.read_text())
    rows=[grade(d['chart'],r,f,a) for r in d['results'] for f in r['eligible'] for a in f['atoms']]
    return dict(chart=d['chart'],atoms=len(rows),results=rows)
if __name__=='__main__':print(json.dumps(run(Path(sys.argv[1])),separators=(',',':')))
