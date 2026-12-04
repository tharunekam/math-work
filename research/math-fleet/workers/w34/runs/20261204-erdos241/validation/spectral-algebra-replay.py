import sympy as s,json
n,m,L=s.symbols('n m L', positive=True)
b0=n*n; b1=(n-1)**2; b2=s.Integer(1)
c1=s.Integer(1); c2=2*(n-1); c3=n*n
T=s.Matrix([[0,b0,0,0],[c1,b0-b1-c1,b1,0],[0,c2,b0-b2-c2,b2],[0,0,c3,0]])
x=s.symbols('x')
char=s.factor(T.charpoly(x).as_expr())
assert s.expand(char-(x-n*n)*(x-n)*(x+1)*(x+n))==0
v=(n*n+1)*(n+1)/2
f=(n*n+1)*(n-1)/4
assert s.simplify(1+2*f+n*n-v)==0
moments={}
for k in range(1,5):
    value=s.factor((f*2**k+n*n*(1-1/n)**k)/v)
    moments[str(k)]={"exact_nonprincipal_average":str(value),"limit":str(s.limit(value,n,s.oo))}
S1=1-L/m**2
S2=2-1/m-L/m
S3=6-L-9/m+4/m**2
stab=s.expand(S3-4*S2+4*S1)
assert s.expand(stab-(2-L+(4*L-5)/m+(4-4*L)/m**2))==0
Dmass=s.expand((2*m*m-m)+(m*m-m)*(4*m-4))
Dsecond=s.expand((2*m*m-m)**2+(m*m-m)*(4*m-4)**2)
eff=s.expand(Dsecond+(2*m-4)*(m**4-Dmass))
print(json.dumps({"scope":"symbolic algebra only; graph existence is cited separately",
"intersection_array_characteristic_polynomial":str(char),
"order":str(v),"multiplicity_of_plus_minus_n":str(f),
"nonprincipal_X_moments":moments,
"two_point_stability_identity":str(stab),
"sum_R4_on_D":str(Dmass),"sum_R4_squared_on_D":str(Dsecond),
"second_moment_with_effective_2m_minus4_before_exception_error":str(eff)},indent=2))
