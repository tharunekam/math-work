// New Magma session with default proven class-group bounds.
A<u> := PolynomialRing(Rationals());
K<a> := NumberField(A![-2124,6900,-6280,-14440,49400,-73336,67340,-40540,15240,-2760,4,-20,85,-5,-5,1]);
R<T> := PolynomialRing(K);
H := T^6+32*T^5-8100*T^3+32*9^4*T+36*9^5;
fac := Factorization(H);
Q := [v[1] : v in fac | Degree(v[1]) eq 2][1];
V := [v[1] : v in fac | Degree(v[1]) eq 4][1];
assert Q*V eq H;
g := Evaluate(V,T+18)/Evaluate(Q,18);
q2,d,c,b,a4 := Explode(Coefficients(g));
assert IsSquare(q2);
C := T^3+c*T^2+(b*d-4*q2*a4)*T+(a4*d^2+q2*b^2-4*a4*c*q2);
assert IsIrreducible(C);
E := EllipticCurve([K!0,c,K!0,b*d-4*q2*a4,a4*d^2+q2*b^2-4*a4*c*q2]);
print "root7 field degree",Degree(K),"cubic degree",Degree(C);
time S := TwoSelmerGroup(E);
print "root7 Selmer rank",Valuation(#S,2);
