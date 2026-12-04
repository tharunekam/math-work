"""Symbolic elimination for the one-old-distance Harborth cohort.
This verifies an algebraic identity, not the unrestricted Erdős problem.
"""
import itertools,json,hashlib,pathlib
import sympy as s

R,c,d,r=s.symbols('R c d r')
S1=lambda R:8*R+4*(1+r)
S2=lambda R:8*R**2+16*(1+r)*R+4*(1+r*r)
S3=lambda R:8*R**3+36*(1+r)*R**2+36*(1+r*r)*R+4*(1+r**3)
delta=(d-c)/8
radius=(9*c+7*d)/16-(1+r)
assert s.expand(S1(R+delta)-S1(R)-d+c)==0
assert s.expand((S2(R+delta)-S2(R)-d*d+c*c).subs(R,radius))==0
residual=s.factor((S3(R+delta)-S3(R)-d**3+c**3).subs(R,radius))
rho=2-s.sqrt(3)
C=[2,4,2*rho,4*rho]
rows=[]
for i,j in itertools.combinations(range(4),2):
    v=s.simplify(residual.subs({c:C[i],d:C[j],r:rho}))
    assert v!=0
    rows.append({'indices':[i,j],'residual':str(v)})
print(json.dumps({'scope':'Algebraic first-three-moment omission certificate',
    'factorization':str(residual),'nonzero_pair_residuals':rows,
    'source_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()},indent=2))
