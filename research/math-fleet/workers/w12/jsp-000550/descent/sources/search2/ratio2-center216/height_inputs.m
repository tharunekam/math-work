// Numerical height diagnostics for the finite-index and coefficient estimates.
Q:=Rationals(); R<t>:=PolynomialRing(Q);
C:=HyperellipticCurve(9*t^6+32*t^5-100*t^3+32*t+36); J:=Jacobian(C);
O:=C![1,3,0]; Om:=C![1,-3,0];
G:=[(C![-1,9,1])-O,(C![1,3,1])-O,(C![2,30,1])-O,Om-O];
assert 2*G[1]+G[3]-2*G[4] eq (C![8/7,-822/343,1])-O;
print "KUMMER HEIGHT DIFFERENCE UPPER",HeightConstant(J);
H:=Matrix(4,4,[ (CanonicalHeight(G[i]+G[j] : Precision:=40)-CanonicalHeight(G[i] : Precision:=40)-CanonicalHeight(G[j] : Precision:=40))/2 : i,j in [1..4]]);
print "GRAM",H;
print "DETERMINANT",Determinant(H);
