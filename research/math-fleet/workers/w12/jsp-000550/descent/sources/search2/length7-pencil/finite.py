"""Check both explicit reduction atlases; parse completed Magma transcripts."""
import ast
import json
from math import gcd,prod
from pathlib import Path
import re
import sympy as s
here=Path(__file__).resolve().parent
basis=json.loads((here/'grid.json').read_text())['quotient']['explicit_integral_basis']
counts=json.loads((here.parents[1]/'general/length7-factors/factors.json').read_text())['data']
known={z['prime']:sum(z['frobenius'])for z in counts if (z['residue']-2)%z['prime']==0}
assert gcd(known[11],known[13],known[17])==1
assert all(any(q!=p and n%p for q,n in known.items()) for p in known)
x=s.symbols('x');f=x*(x*x-1)*(x*x-4)*(x*x-9)
def atlas(p,source):
    # Assert that prescribed basis, prime, coefficient, and group order in the actual input agree.
    sc=(here/source).read_text()
    assert ast.literal_eval(sc.split('bs:=')[1].split(';')[0])==basis and f'p:={p};' in sc and 'r:=k!2; lam:=k!2;'in sc
    assert f'eq {known[p]};' in sc
    h=lambda t,w:sum(c*(t**n-2*(1-2*t)**n)*w**j for j,(n,c)in enumerate([(1,-36),(3,49),(5,-14),(7,1)]))
    t,w=s.symbols('t w')
    H=s.Poly(h(t,w),t,w,modulus=p)
    Ht,Hw=H.diff(t),H.diff(w)
    allpts=[(2*pow(5,-1,p)%p,0)]
    for i,j in basis:
        u=(i+2*j)%p
        assert u!=0
        allpts.append((j*pow(u,-1,p)%p,u*u%p))
    assert len(set(allpts))==17
    for z in allpts:assert int(H(*z))%p==0 and (int(Ht(*z))%p or int(Hw(*z))%p)
    return allpts
def output(path,p):
    sc=path.read_text()
    inv=ast.literal_eval(sc.split('INVARIANTS ')[1].splitlines()[0])
    assert inv[-1]==0 and prod(inv[:-1])==known[p]
    out={}
    for ell,rank,raw in re.findall(r'MOD (\d+) DIM (\d+) ROWS (\[\n(?:\[ [^]]* \],?\n)+\])',sc):
        ell,rank=int(ell),int(rank);M=ast.literal_eval(raw)
        assert len(M)==16 and all(len(v)==sum(i%ell==0 for i in inv[:-1]) for v in M)
        assert all(0<=int(v)<ell for row in M for v in row)
        mat=s.polys.matrices.DomainMatrix.from_Matrix(s.Matrix(M)).convert_to(s.GF(ell))
        assert mat.rank()==rank
        out[ell]=M
    assert set(out)=={l for l in [2,3,5,7] if known[p]%l==0}
    return inv,out
if __name__=='__main__':
    atlases={p:atlas(p,f)for p,f in [(11,'pilot.m'),(13,'next13.m')]}
    i,v=output(here/'pilot-magma.txt',11)
    result=dict(verified_atlases=atlases,known_good_orders=known,rational_torsion_order=1,
                raw_p11_invariants=i,p11_columns={l:[x[0] for x in v[l]]for l in sorted(v)})
    if (here/'next13-magma.txt').is_file():
        j,w=output(here/'next13-magma.txt',13)
        combined=[list(x)+list(y) for x,y in zip(v[2],w[2])]
        rank=s.polys.matrices.DomainMatrix.from_Matrix(s.Matrix(combined)).convert_to(s.GF(2)).rank()
        assert f'JOINT TWO-DIMENSION {rank}' in (here/'next13-magma.txt').read_text()
        result.update(raw_p13_invariants=j,p13_column=[x[0]for x in w[2]],joint_mod2_rank=rank)
    print(json.dumps(result,indent=2))
