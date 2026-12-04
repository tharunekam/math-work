import sympy as s
x,y,a,b=s.symbols('x y a b')
C=y**3-x**3+a**3-b**3
basis=(1,x,y,x*x,x*y,y*y)
def solve(A,B):
    cols=[]
    for z in [B*t for t in basis]+[-A*t for t in basis]:
        z=s.Poly(s.rem(z,C,y),x,y)
        cols.append(z.as_dict())
    mons=sorted(set().union(*(q.keys() for q in cols)))
    M=s.Matrix([[q.get(k,0) for q in cols] for k in mons])
    ker=M.nullspace()
    for v in ker:
        v=[s.factor(k) for k in v]
        print('N=',s.collect(sum(v[i]*basis[i] for i in range(6)),[x,y]),' D=',s.collect(sum(v[i+6]*basis[i] for i in range(6)),[x,y]))
print('minus')
solve(x*y*y+a*a*b,x*x*y+a*b*b)
