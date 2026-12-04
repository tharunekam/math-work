"""Independent exact coefficient expansion for one or two actual forest cuts."""
from itertools import combinations, permutations, product
from pathlib import Path
import datetime, hashlib, json

root=Path(__file__).parent
top=[(0,0,1,2),(0,0,1,-2),(1,0,0,2),(1,0,0,-2),
     (0,0,2,1),(0,0,-2,1),(0,1,2,0),(0,1,-2,0),
     (1,0,0,0),(0,1,0,0),(0,0,0,0),(0,0,0,0)]
perms=[(p,(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))) for p in permutations(range(4))]
def det4(c):
    return sum(s*c[p[0]][0]*c[p[1]][1]*c[p[2]][2]*c[p[3]][3] for p,s in perms)
def one_coefficients():
    return [(ids,[(-1)**k*det4([top[ids[q]] for q in range(5) if q!=k]) for k in range(5)]) for ids in combinations(range(11),5)]
def two_coefficients():
    out=[]
    for ids in combinations(range(12),6):
        terms=[]
        for a,b in combinations(range(6),2):
            c=(-1)**(a+b+1)*det4([top[ids[q]] for q in range(6) if q not in (a,b)])
            if c:terms.append((ids[a],ids[b],c))
        if terms:out.append((ids,terms))
    return out
def single():
    cof=one_coefficients();rows=[]
    for bits in product((0,1),repeat=4):
        if sum(bits) in (0,4):continue
        x,y,z,w=bits
        for h,u in product((0,1),(-1,0,1)):
            delta=[x+y,-z-w,x+z,-y-w,h,h,0,0,u,0,1]
            units=[]
            for ids,coeff in cof:
                d=sum(delta[i]*c for i,c in zip(ids,coeff))
                if abs(d)==1:units.append((ids,d))
            rows.append({'bits':bits,'h':h,'u':u,'unit_count':len(units),'witness':units[0] if units else None})
    terminals=[r for r in rows if sum(r['bits'])==1]
    assert len(terminals)==24 and sum(bool(r['unit_count']) for r in terminals)==20
    return {'cases':len(rows),'unit_cases':sum(bool(r['unit_count']) for r in rows),'terminal_cases':terminals,'all_nonunit_cases':[r for r in rows if not r['unit_count']]}
def double():
    # Old source rows are a,b,p,j. G is sourced at p and H at j.
    # At p the exchange has H repeated pairs r+s,t+v and B pairs r+t,s+v.
    cof=two_coefficients(); rows=[]
    for jj,pp in product(range(4),repeat=2):
        x,y,z,w=[int(i==jj) for i in range(4)]
        r,s,t,v=[int(i==pp) for i in range(4)]
        # The separate one-cut restrictions force these singleton bits and pure contributions.
        hg=hh=0
        ua=-1 if jj in (0,2) else 1
        ub=-1 if pp in (0,2) else 1
        dj=[x+y,-z-w,x+z,-y-w,hh,hh,0,0,ua,0,1,0]
        dp=[hg,hg,0,0,r+s,-t-v,r+t,-s-v,0,ub,0,1]
        units=[];nonzero=[]
        for ids,terms in cof:
            d=sum(c*(dj[a]*dp[b]-dj[b]*dp[a]) for a,b,c in terms)
            if d:nonzero.append(abs(d))
            if abs(d)==1:units.append((ids,d))
        rows.append({'j_isolated':jj,'p_isolated':pp,'delta_j':dj,'delta_p':dp,'unit_count':len(units),'witness':units[0] if units else None,'nonzero_abs_determinants':sorted(set(nonzero))})
    return {'cases':len(rows),'unit_cases':sum(bool(r['unit_count']) for r in rows),'rows':rows}

out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact independent one-cut determinant verification and exploratory simultaneous two-target cuts for two selected exchange tetrahedra and pure exterior columns. No assertion that these columns exhaust the actual boundary.','one_cut':single(),'two_cuts':double()}
(root/'cut-minors.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'one_cut_cases':out['one_cut']['cases'],'one_cut_unit_cases':out['one_cut']['unit_cases'],'two_cut_cases':out['two_cuts']['cases'],'two_cut_unit_cases':out['two_cuts']['unit_cases'],'receipt_sha256':hashlib.sha256((root/'cut-minors.json').read_bytes()).hexdigest()}))
