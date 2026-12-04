Q:=Rationals();R<t>:=PolynomialRing(Q);
J:=Jacobian(HyperellipticCurve(36*t^6+96*t^5-300*t^3+96*t+81));
print "HEIGHT32",HeightConstant(J);
