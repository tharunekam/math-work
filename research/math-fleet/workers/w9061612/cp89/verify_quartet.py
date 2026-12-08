"""Check binary (3,4,6) rank assignments with exact planar quartet determinants.

From the repository root, run this file for CP89. For another binary row pass
its one-based corpus ordinal and four comma-separated site numbers. A failed
certificate is reported as unresolved, with nonzero exit status.
"""
from collections import defaultdict
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import sys

import numpy as np
import sympy as S

ROOT=Path('research/math-fleet/workers/w9061612')
W05=Path('research/math-fleet/workers/w05/runs/20261203T2355Z-jsp000899')
def load(name, path, blob):
    raw=path.read_bytes()
    assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()==blob
    spec=spec_from_file_location(name,path)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

coords=load('cp84coords',ROOT/'cp84/verify_rank.py','a1f3c0aee83bfa1a126c4abe838127d437606994')
audit=load('w05audit',W05/'resume_20261205/guarded_256_33/audit_256.py','c45d375119571d8437c64384377a27fd10604e4f')
bern=load('cp51bern',ROOT/'cp51/verify_word.py','54b8122bb62887ab5a28c616849c4610076ef283')
audit.coordinate_lengths=coords.coordinate_lengths
T,R=S.symbols('t r')
BOX=((0,9,25),(0,1,1))

def coordinates(poly):
    # t=y^2 and r=x/y, where x,y are the positive tangent half-angles.
    data={}
    for (i,j),coefficient in poly.terms():
        assert (i+j)%2==0
        data[((i+j)//2,i)]=coefficient
    return S.Poly.from_dict(data,(T,R))

def positive_units(poly):
    # Remove factors strictly positive on the entire open physical box.
    if poly.is_zero:
        return poly
    for value in (T,R,1+T,1-R,1+R,1+T*R**2):
        factor=S.Poly(value,T,R)
        while poly.rem(factor).is_zero:
            poly=poly.exquo(factor)
    return poly.primitive()[1]

def coefficients(poly):
    p=positive_units(poly)
    if p.is_zero:
        return np.zeros((1,1),dtype=object)
    degrees=tuple(map(int,p.degree_list()))
    data=np.zeros(tuple(k+1 for k in degrees),dtype=object)
    for ix,c in p.terms():
        assert c.is_Integer
        data[ix]=int(c)
    for axis,(lo,hi,d) in enumerate(BOX):
        matrix=bern.bernstein_matrix(degrees[axis],lo,hi,d)
        data=bern.apply(matrix,data,axis)
    return data

def certificate(factor,conditions):
    tree=[]
    def walk(p,g,faces,level):
        if any(np.max(q)<=0 for q in g):
            tree.append('rank-infeasible')
            return True
        if bern.strictly_positive(p,faces):
            tree.append('positive')
            return True
        if bern.strictly_positive(-p,faces):
            tree.append('negative')
            return True
        if level==18:
            return False
        axis=level%2
        tree.append(['split',axis])
        children=bern.split(p,axis)
        subconditions=[bern.split(q,axis) for q in g]
        for side,child in enumerate(children):
            updated=faces.copy()
            left,right=updated[axis]
            updated[axis]=(left,True) if side==0 else (True,right)
            if not walk(child,[m[side] for m in subconditions],updated,level+1):
                return False
        return True
    if not walk(coefficients(factor),conditions,[(False,False)]*2,0):
        return None
    return {'factor':str(factor.as_expr()),'tree':tree}

def quartet_check(row,ranks,quartet):
    J,mask,word,packed=row
    groups=defaultdict(list)
    for edge,form in coords.coordinate_lengths(J,mask,word).items():
        groups[form].append(edge)
    powers=tuple(max(abs(h[i]) for form in groups for h,_ in form) for i in range(2))
    known={}
    fixed={}
    for rank,(form,edges) in zip(ranks,groups.items(),strict=True):
        poly=sum((weight*audit.num(h,powers) for h,weight in form),audit.Z)
        if rank in known and known[rank]!=poly:
            # Tied forms that are generally different require a separate equality-conditioned proof.
            return None
        known[rank]=poly
        for e in edges:
            fixed[e]=rank
    bounds=[]
    for i,j in combinations(quartet,2):
        e=coords.ck(i,j)
        offset=2*(6*e[0]+e[1]-1)
        lo,hi=tuple(map(int,packed[offset:offset+2]))
        if e in fixed:
            assert lo<=fixed[e]<=hi
            lo=hi=fixed[e]
        if any(k not in known for k in range(lo,hi+1)):
            return None
        bounds.append(range(lo,hi+1))
    order=sorted(known)
    conditions=[coefficients(coordinates(known[b]-known[a])) for a,b in zip(order,order[1:])]
    conditions.append(coefficients(S.Poly(1-16*T*R**2,T,R)))
    output=[]
    for edge_ranks in product(*bounds):
        determinant=coordinates(bern.gram([known[k] for k in edge_ranks]))
        if determinant.is_zero:
            return None
        parts=[]
        for factor,multiplicity in determinant.factor_list()[1]:
            f=positive_units(factor)
            if f.total_degree()==0:
                continue
            proof=certificate(f,conditions)
            if proof is None:
                return None
            parts.append({**proof,'multiplicity':multiplicity})
        output.append({'edge_ranks':edge_ranks,'factors':parts})
    return output

def main():
    index=int(sys.argv[1]) if len(sys.argv)>1 else 5
    quartet=tuple(map(int,sys.argv[2].split(','))) if len(sys.argv)>2 else (0,6,7,11)
    assert tuple(sorted(set(quartet)))==quartet and len(quartet)==4 and 0<=quartet[0]<quartet[-1]<13
    rows=coords.rows(ROOT/'cp84/pair346_rank_output.txt')
    assert 1<=index<=len(rows)
    row=rows[index-1]
    J,mask,word,_=row
    assert set(word)-{'0'}=={'1','2'}
    assert audit.H=={audit.x:S.Rational(1,4),audit.y:S.Rational(3,5)}
    # Chord ranks for the two single-turn lengths give x<y on this binary word.
    # Verify their order on every residual rank assignment before using r<1.
    groups=list(dict.fromkeys(coords.coordinate_lengths(J,mask,word).values()))
    unit_chords=[((h,-2),((0,0),2)) for h in [(-1,0),(0,-1)]]
    ia,ib=(groups.index(f) for f in unit_chords)
    counts,ranks=audit.verify(*row)
    if index==5 and quartet==(0,6,7,11):
        assert (J,mask,word)==((0,1,2,3,4,5),37,'1012002021010')
        assert list(map(tuple,ranks))==[(1,8,7,3,5,2,6),(1,8,7,3,6,2,5)]
    assignments=[]
    for ranks_row in ranks:
        if ranks_row[ia]>=ranks_row[ib]:
            assignments.append({'ranks':ranks_row,'certificate':None})
            continue
        assignments.append({'ranks':ranks_row,'certificate':quartet_check(row,ranks_row,quartet)})
    closed=all(r['certificate'] is not None for r in assignments)
    print(json.dumps({'position':index,'marked':J,'mask':mask,'word':word,'stock_counts':dict(counts),
                      'quartet':quartet,'assignments':assignments,'excluded':closed,
                      'whole_target_lean_checked':False},indent=2))
    return 0 if closed else 1
if __name__=='__main__':
    sys.exit(main())
