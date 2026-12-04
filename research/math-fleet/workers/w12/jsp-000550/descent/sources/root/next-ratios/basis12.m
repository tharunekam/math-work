Q:=Rationals(); R<t>:=PolynomialRing(Q);
f:=9*t^6+192*t^5-600*t^3+192*t+1296; C:=HyperellipticCurve(f); J:=Jacobian(C);
O:=C![1,3,0]; Om:=C![1,-3,0]; O12:=C![12, 8580, 1];
assert 25*(t^3-12)^2-f eq 16*(t^5-12)*(t-12);
G:=[(C!P)-O : P in [[-22, 6108, 1], [-2, 12, 1], [-1, 39, 1], [0, 36, 1], [1, 33, 1], [2, 60, 1], [4, 444, 1], [12, 8580, 1], [-1, 285, 2], [1, 291, 2], [-106, 94812, 5], [8, 4524, 5], [-1, 12225, 7], [-8, 27708, 9], [-20, 43404, 11], [15, 42081, 11], [52, 1024644, 17], [-34, 365508, 21], [38, 629772, 27], [-34, 2957460, 43], [129, 17603331, 76]]]; Append(~G,Om-O);
print "COEFFICIENT 12 CONTROLS",#G;
print "HEIGHT12",HeightConstant(J);
A,phi,finite,complete:=MordellWeilGroup(J);
print "DECOMPOSITION",Invariants(A),"FLAGS",finite,complete;
print "IMAGES"; for i in [1..Ngens(A)] do print phi(A.i); end for;
if complete then
 gs:=[g @@ phi : g in G]; print "COORDINATES",gs;
 print "INDEX",Index(A,sub<A|gs>); print "TRACE", (3*(Om-O)-(O12-O)) @@ phi;
end if;
