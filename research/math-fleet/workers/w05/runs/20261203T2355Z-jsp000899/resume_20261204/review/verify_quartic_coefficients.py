"""Independent symbolic check of the four-anchor real-line argument."""
import sympy as s
x, y, p, q = s.symbols("x y p q", real=True)
a = s.symbols("a")
z, w = x+s.I*y, p+s.I*q
c = s.conjugate
F = (w-a*a)*(a*c(z)-1)**2 - (a*a*c(w)-1)*(z-a)**2
U, V, T = w+z*z, w*c(z)+z, s.im(w*c(z)**2).expand()
assert s.expand(F - (U-2*V*a+2*s.I*T*a**2+2*c(V)*a**3-c(U)*a**4)) == 0
assert s.expand(T - s.im(V*c(z))) == 0
print("Quartic coefficients and T = Im(V conjugate(z)): both exact identities.")
