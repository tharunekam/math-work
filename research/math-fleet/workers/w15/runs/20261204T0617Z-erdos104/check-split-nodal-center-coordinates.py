"""Exact verification of physical unit-circle centers using their cubic polynomial."""
import sympy as sp

s, a, b = sp.symbols("s a b", nonzero=True)
w = s**2
v = s**3
S = (1 / v - v) / 2
d = 1 / (a * b)
marks = (a, b, d)
half_angles = [(1 - w**2 * z) / (s * (w + z)) for z in marks]
t1, t2, t3 = half_angles
e1 = sum(marks)
e2 = a * b + b * d + d * a
pole = sp.prod(w + z for z in marks)
U = -4*w*(1+w**3) - e2*w**2*(w**3-1) + e1*(w**3-1)
V = 1-w**6 + e2*w*(3*w**3-1) + e1*w**2*(w**3-3)
cx = (1 + t1*t2 + t2*t3 + t3*t1) / 4
cy = (t1 + t2 + t3 - S) / 2
assert sp.cancel(4*w*pole*cx + U) == 0
assert sp.cancel(4*s**3*pole*cy + V) == 0
assert sp.cancel(t1*t2*t3 + 2*cy - S) == 0
assert sp.cancel(1+t1*t2-(1+w**3)*(1+w*a*b)/(w*(w+a)*(w+b))) == 0
assert sp.cancel(t1-t2-(1+w**3)*(b-a)/(s*(w+a)*(w+b))) == 0
print("Exact symbolic checks passed for both physical center coordinates, the cubic constant term, and both normal-separation factors.")
