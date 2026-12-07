"""Verify the polynomial identities in QuadraticBaseChanges.md."""
import sympy as s

v, ell = s.symbols("v ell")
h, k = s.symbols("h k", nonzero=True)

def factors(U, X):
    return 1+X, 1+(U+1)*X, 1+U**2*X

def zero(expression):
    assert s.cancel(expression) == 0

# These two identities locate every common B,C factor.
U = h*v**2+v+ell
X = k*v**2-1
A, B, C = factors(U, X)
phi = U**2-U-1
M = X-U+2
zero(U**2*B-(U+1)*C-phi)
zero((U+1)*M-B+phi)
zero(phi-(k**2*v**4+k*v**2-1)+M*(U+k*v**2))

# The forced monic quadratic square is read from the v^3 and v terms.
q = v**2+v/(2*h)-1/k
difference = s.Poly(s.cancel(B/(h*k)-q**2), v)
assert difference.degree() == 2
zero(difference.coeff_monomial(v**2)
     -((ell+1)/h+1/k-1/(4*h**2)))
zero(difference.coeff_monomial(1)+ell/(h*k)+1/k**2)
zero(difference.coeff_monomial(v**2).subs(ell,-h/k)
     -(4*h-1)/(4*h**2))

# The remaining cubic-square obstruction is nonzero for every k != 0.
special_C = s.expand(C.subs({h:s.Rational(1,4),ell:-1/(4*k)})/(k/16))
r = v**3+4*v**2-3*v/(2*k)-2/k
residual = 3*v**2/(4*k**2)+2*v/k**2+16/k-4/k**2-1/k**3
zero(special_C-r**2-residual)
assert s.Poly(residual,v).degree() == 2
zero(s.Poly(residual,v).LC()-3/(4*k**2))

# All three unordered assignments of the distinct rational A roots.
endpoint_rows = []
for first, last in [(-1,0),(0,1),(-1,1)]:
    U = h*v*(v-1)+(last-first)*v+first
    X = k*v*(v-1)-1
    A, B, C = factors(U,X)
    assert s.degree(B,v) == 4
    assert s.degree(C,v) == 6
    values = tuple(s.expand(f).subs(v,z) for f in [B,C] for z in [0,1])
    endpoint_rows.append(values)
    if (first,last)==(-1,1):
        zero(X-U+2-(v-1)*((k-h)*v-2))
assert endpoint_rows == [(1,0,0,1),(0,-1,1,0),(1,-1,0,0)]
print("Verified the three endpoint assignments and all double-root identities.")

# Arithmetic strengthening when A has a double root.
U=h*v**2+v+ell
X=k*v**2-1
C=s.expand(1+U**2*X)
r=v**3+v**2/h+(ell/h-1/(2*k))*v-1/(2*h*k)
residual=s.Poly(s.cancel(C/(h**2*k)-r**2),v)
zero(residual.coeff_monomial(v**2)+(h+4*k*ell)/(4*h*k**2))
zero(residual.coeff_monomial(v)+(h+2*k*ell)/(2*h**2*k**2))
normalized=s.expand(16*k**2*C.subs({h:s.Rational(1,4),ell:-1/(4*k)}))
obstruction=65536*k**4+6544*k**3-16944*k**2-409*k+256
zero(s.discriminant(normalized,v)+2**22*k**22*obstruction)
for exponent in range(-16,9):
    for sign in (-1,1):
        candidate=sign*s.Rational(2)**exponent
        assert obstruction.subs(k,candidate)!=0
print("Verified the double-root arithmetic discriminant and all50 rational-root candidates.")
