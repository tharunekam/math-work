# Sage inputs for the two known-point auxiliary curves over the real cubic field.
R.<T> = PolynomialRing(QQ)
K.<eta> = NumberField(T^3 - 16889935468)
N = ZZ(912056515272)
beta = 108 * eta^2

def known_auxiliary(h):
    h = ZZ(h)
    m = 6*h
    k = K(12*N)/m
    delta = k-beta
    scale = beta/h
    b = -h*eta^2*(eta-h)^3
    curve = EllipticCurve(K, [0, 0, 0, 0, b])
    marked = curve(eta*(eta-h), eta*(eta-h)^2)
    assert scale^6*b == -beta*k^2*delta^3
    assert scale^2*marked[0] == k*delta
    assert scale^3*marked[1] == k*delta^2
    return curve, marked

A342, Q342 = known_auxiliary(57)
A5208, Q5208 = known_auxiliary(868)
