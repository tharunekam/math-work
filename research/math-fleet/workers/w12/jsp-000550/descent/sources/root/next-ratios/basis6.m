Q:=Rationals(); R<t>:=PolynomialRing(Q);
f:=9*t^6+96*t^5-300*t^3+96*t+324; C:=HyperellipticCurve(f); J:=Jacobian(C);
O:=C![1,3,0]; Om:=C![1,-3,0]; O6:=C![6, 1050, 1];
assert 25*(t^3-6)^2-f eq 16*(t^5-6)*(t-6);
G:=[(C!P)-O : P in [[-11, 939, 1], [-2, 6, 1], [-1, 21, 1], [0, 18, 1], [1, 15, 1], [2, 42, 1], [6, 1050, 1], [10, 4278, 1], [-1, 141, 2], [1, 147, 2], [4, 378, 3], [19, 35295, 4], [-56, 140682, 5], [-52, 26454, 5], [7, 1851, 5], [-10, 8166, 7], [13, 10815, 8], [-16, 14910, 9], [-3, 17409, 10], [-15, 98049, 17]]]; Append(~G,Om-O);
print "COEFFICIENT 6 CONTROLS",#G;
print "HEIGHT6",HeightConstant(J);
A,phi,finite,complete:=MordellWeilGroup(J);
print "DECOMPOSITION",Invariants(A),"FLAGS",finite,complete;
print "IMAGES"; for i in [1..Ngens(A)] do print phi(A.i); end for;
if complete then
 gs:=[g @@ phi : g in G]; print "COORDINATES",gs;
 print "INDEX",Index(A,sub<A|gs>); print "TRACE", (3*(Om-O)-(O6-O)) @@ phi;
end if;
