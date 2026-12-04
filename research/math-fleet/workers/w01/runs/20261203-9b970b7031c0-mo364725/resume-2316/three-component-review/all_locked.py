"""All 22 optional types, via independent Boolean-lattice gcd and unit-minor transforms."""
import json
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import numpy as np
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
from incidence import records,physical_locks,normalized
from even import BASE,EXT,det
from splits import incidence_check
V=sorted(BASE+EXT);N=len(V);IX={v:i for i,v in enumerate(V)}
def corpus():
    out=defaultdict(set);counts=Counter()
    for edges in product((0,1,-1,2,-2,3,-3),repeat=6):
        rows=records(edges)
        if rows is None:continue
        groups=[];ordinary=[];m=0;r=[0]*N
        for bs,occ,g,s,t in rows:
            if len(occ)==3 and len(g)<=2:
                rep=g[t]
                if len(set(k for _,k in rep))!=1:break
                groups.append([u for u,_ in rep])
            v=tuple(sum(u for _,c,u in occ if c==j) for j in (1,2,3))
            if len(occ)==2:ordinary.append((occ[0][0],occ[1][0],any(v)))
            if any(v):
                w,sg=normalized(v);i=IX[w];m|=1<<i;r[i]+=bs*sg
        else:
            counts['face_conditions']+=1
            if not physical_locks(groups,ordinary):continue
            counts['balanced_group_conditions']+=1
            if any(r):
                counts['nonzero_relations']+=1
                out[m].add(normalized(r)[0])
    counts['relation_vectors']=len(set.union(*out.values()))
    return out,dict(counts)
def min_mask(masks):
    result=masks.copy()
    for p in permutations(range(3)):
        for a,b in product((-1,1),repeat=2):
            sg=(1,a,b)
            tr=[IX[normalized(tuple(sg[j]*v[p[j]] for j in range(3)))[0]] for v in V]
            calc=np.zeros_like(masks)
            for off in range(0,N,7):
                trpart=tr[off:off+7]
                lut=[sum(1<<t for j,t in enumerate(trpart) if v>>j&1) for v in range(1<<len(trpart))]
                calc|=np.array(lut,dtype=masks.dtype)[(masks>>off)&(len(lut)-1)]
            np.minimum(result,calc,out=result)
    return result
def run():
    tab,geom=corpus()
    gcd=np.zeros(1<<N,dtype=np.uint8);units=np.zeros_like(gcd)
    for i,j,k in combinations(range(N),3):
        a=abs(det(V[i],V[j],V[k]));bit=(1<<i)+(1<<j)+(1<<k)
        assert a<256;gcd[bit]=a;units[bit]=int(a==1)
    for i in range(N):
        stride=1<<i
        g=gcd.reshape(-1,stride*2);u=units.reshape(-1,stride*2)
        np.gcd(g[:,stride:],g[:,:stride],out=g[:,stride:])
        np.maximum(u[:,stride:],u[:,:stride],out=u[:,stride:])
    all_masks=np.arange(1<<N,dtype=np.int32)
    odd=all_masks[(units==0)&(gcd%2==1)]  # Image has full F₂-rank exactly when determinant gcd is odd.
    reps=odd[odd==min_mask(odd)]
    C=Counter(possible_supports=len(gcd),no_unit_supports=int(np.count_nonzero(units==0)),
              binary_surjective=len(odd),signed_orbits=len(reps))
    sols=[]
    for m in reps:
        m=int(m)
        if gcd[m]!=1:continue
        C['primitive_orbits']+=1
        sel=[i for i in range(N) if (m>>i)&1];need=len(sel)-3
        rr={r for u,zs in tab.items() if u&m==u for r in zs}
        if len(rr)<need:continue
        C['enough_relations']+=1
        mat=Matrix([[r[i] for i in sel] for r in rr])
        diag=smith_normal_form(mat,domain=ZZ).diagonal()
        nz=[abs(int(x)) for x in diag if x]
        if len(nz)!=need:continue
        C['full_rational_relation_rank']+=1
        if not all(x==1 for x in nz):continue
        C['saturated_relation_lattice']+=1
        core=tuple(V[i] for i in sel if V[i] not in BASE)
        p2=IX[(0,3,0)]
        rows=sorted([[(V[i],r[i]) for i in sel if r[i]] for r in rr if r[p2]])
        sols.append({'mask':m,'core':core,'even_axes':[V[i] for i in sel if V[i] in BASE],'P2_relations':rows,'total_projected_relations':len(rr)})
    assert len({str(z['core']) for z in sols})==1 and len({str(z['P2_relations']) for z in sols})==1
    core=sols[0]['core']; assert len(core)==10
    cases=[]
    for r in sols[0]['P2_relations']:
        non=[v for v,k in r]; P=core.index((0,3,0)); G=core.index(next(v for v in non if v[0]==0 and v[1]==1));B=core.index(next(v for v in non if v[0]==1 and v[1]==-1));D=core.index(next(v for v in non if v[0]==1 and v[1]==1))
        opts=[range(min(0,v[1]),max(0,v[1])+1) for v in core];opts[P]=(1,2)
        legal=[z for z in product(*opts) if -z[B]!=z[D] and z[P]==z[G]-z[B]+z[D]]
        cases.append(incidence_check(core,legal))
    return {'tetrahedra':geom,'support_counts':dict(C),'solutions':sols,'ten_core_splits':cases}
if __name__=='__main__':print(json.dumps(run(),indent=2))
