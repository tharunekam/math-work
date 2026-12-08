"""Check exact relation lattices and Jacobian rank lower bounds for catalogue tables 27–55."""

import gzip
import hashlib
import importlib.util
import json
import re
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt, prod
from pathlib import Path

BASE = Path(__file__).resolve().parent


def sibling(name):
    spec = importlib.util.spec_from_file_location(name, BASE/(name+'.py'))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def rank(rows):
    basis = {}
    for v in rows:
        z = list(map(Fraction,v))
        for j,e in sorted(basis.items()):
            if z[j]:
                z = [a-z[j]*b for a,b in zip(z,e,strict=True)]
        if any(z):
            j = next(i for i,a in enumerate(z) if a)
            basis[j] = [a/z[j] for a in z]
    return len(basis)


def primitive_basis(relations,n):
    k = rank(relations)
    if k == 0:
        return [], []
    assert k in (1,2)
    rs = sorted(relations,key=lambda r:(sum(map(abs,r)),r))
    for rows in combinations(rs,k):
        for cols in combinations(range(n),k):
            if k==1:
                det = rows[0][cols[0]]
            else:
                i,j = cols
                u,v = rows
                det = u[i]*v[j]-u[j]*v[i]
            if abs(det)==1:
                return list(rows), [j+1 for j in cols]
    raise ValueError("No unimodular relation minor")


def binomial_series(a,j,n):
    return [comb(j,k)*a**(j-k) if k<=j else 0 for k in range(n)]


def jets(curve,x,y,n):
    """Taylor coefficients at (x,y) for the implicit square root, in x-x0."""
    a,b,c = [x+d for d in curve]
    f = [a*b*c,a*b+b*c+c*a,a+b+c,1]
    assert y and y*y == f[0]
    result = [Fraction(y)]
    for i in range(1,n):
        other = sum(result[j]*result[i-j] for j in range(1,i))
        result.append(((f[i] if i<len(f) else 0)-other)/Fraction(2*y))
    return result


def check_divisor_relation(curve,points,v):
    degree = sum(map(abs,v))
    matrix = []
    for (a,y),c in zip(points,v,strict=True):
        if not c:
            continue
        n = abs(c)
        yseries = jets(curve,a,y if c>0 else -y,n)
        basis = [binomial_series(a,j,n) for j in range(degree//2+1)]
        for j in range((degree-3)//2+1):
            xs = binomial_series(a,j,n)
            basis.append([sum(xs[r]*yseries[i-r] for r in range(i+1)) for i in range(n)])
        assert len(basis)==degree
        matrix.extend(zip(*basis))
    assert len(matrix)==degree
    jet_rank = rank(matrix)
    assert jet_rank<degree
    return {'degree':degree,'jet_rank':jet_rank}


def finite_field_add(curve,p,P,Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x,y = P
    u,v = Q
    if x==u and (y+v)%p==0:
        return None
    if x==u:
        derivative = sum((x+curve[i])*(x+curve[j]) for i,j in combinations(range(3),2))
        slope = derivative * pow(2*y,-1,p) % p
    else:
        slope = (v-y)*pow(u-x,-1,p) % p
    xx=(slope*slope-sum(curve)-x-u)%p
    return xx,(slope*(x-xx)-y)%p


def finite_multiple(curve,p,P,n):
    result=None
    while n:
        if n%2:
            result=finite_field_add(curve,p,result,P)
        P=finite_field_add(curve,p,P,P)
        n//=2
    return result


def mod_three_rank(curve,points,target):
    basis,selected = {},[]
    torsion_prime = None
    for p in range(11,800):
        if any(p%d==0 for d in range(2,isqrt(p)+1)) or len({b%p for b in curve})!=3:
            continue
        squares=[0]*p
        for y in range(p):
            squares[y*y%p]+=1
        order=1+sum(squares[prod(x+b for b in curve)%p] for x in range(p))
        if order%3:
            if torsion_prime is None:
                torsion_prime = {'prime':p,'cardinality':order}
        elif order%9:
            points3=[finite_multiple(curve,p,(x%p,y%p),order//3) for x,y in points]
            g=next((z for z in points3 if z is not None),None)
            if g is None:
                continue
            log={None:0,g:1,(g[0],-g[1]%p):2}
            original=[log[z] for z in points3]
            row=original[:]
            for j,e in sorted(basis.items()):
                if row[j]:
                    row=[(a-row[j]*b)%3 for a,b in zip(row,e,strict=True)]
            if any(row):
                j=next(i for i,a in enumerate(row) if a)
                basis[j]=[(a*pow(row[j],-1,3))%3 for a in row]
                selected.append({'prime':p,'cardinality':order,'log_vector':original})
        if len(basis)==target and torsion_prime:
            return {'rational_3_torsion_excluded_by':torsion_prime,'rows':selected}
    raise ValueError('insufficient mod-three rank evidence')


def main():
    descent=sibling('verify_residues')
    valuation=sibling('check_algebra')
    raw=(BASE/'catalog27-55-source.txt').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='a184bc15438a15ce1a94c62bd42c436f7548f1ea4649a5d72c7b6c37ba1f6023'
    pattern=rb'^  (\d+) ([0-9,]+) \| ([0-9,]+) \| (\d+),(\d+)\r?$'
    tables={int(q):([int(x) for x in a.split(b',')],[int(x) for x in b.split(b',')])
            for q,a,b,_,_ in re.findall(pattern,raw,re.MULTILINE)}
    assert list(sorted(tables))==list(range(27,56))
    with gzip.open(BASE/'catalogue-lattice.json.gz','rt') as stream:
        search=json.load(stream)
    assert search['coefficient_absolute_bound']==5
    primes=valuation.primes_upto(251)
    result={}
    for q,(aa,bb) in sorted(tables.items()):
        result[q]={}
        for orientation,A,B in [('original',aa,bb),('transposed',bb,aa)]:
            valuation.ROWS,valuation.COLUMNS=A,B
            parts=[]
            for m in (3,4,5):
                for j,I in enumerate(combinations(range(5),m)):
                    part=descent.quotient_certificate(I,A,B)
                    if m==3:
                        val=valuation.rank_witness(I,primes)['elliptic_rank_at_least']
                    elif m==4:
                        val=valuation.quartic_witness(I,primes)['elliptic_rank_at_least']
                    else:
                        val=valuation.genus_two_witness(primes)['jacobian_rank_at_least']
                    part['valuation_rank_lower_bound']=val
                    lower=max(val,part['rank_lower_bound'])
                    if m==3:
                        entry=search['tables'][str(q)][orientation][j]
                        assert [i+1 for i in I]==entry['anchor_columns']
                        assert entry['generating_rows']==part['input_rows_after_torsion_rows']
                        curve=[B[i] for i in I]
                        points=[]
                        for i in entry['generating_rows']:
                            a=A[i-1]
                            roots=[isqrt(a+b) for b in curve]
                            assert all(z*z==a+b for z,b in zip(roots,curve,strict=True))
                            points.append((a,prod(roots)))
                        rels,unit_minor=primitive_basis(entry['primitive_identity_relations'],len(points))
                        upper=len(points)-len(rels)
                        certs=[check_divisor_relation(curve,points,r) for r in rels]
                        if lower<upper:
                            part['mod_3_evidence']=mod_three_rank(curve,points,upper)
                            lower=upper
                        assert lower==upper
                        part.update({'exact_row_span_rank':upper,'relation_lattice_basis':rels,
                                     'unimodular_minor_columns_one_based':unit_minor,'jet_checks':certs})
                    part['proved_rank_lower_bound']=lower
                    parts.append(part)
            result[q][orientation]={'components':parts,'jacobian_rank_lower_bound':sum(x['proved_rank_lower_bound'] for x in parts)}
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
