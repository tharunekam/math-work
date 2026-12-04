Q:=Rationals(); R<t>:=PolynomialRing(Q);
f:=9*t^6+64*t^5-200*t^3+64*t+144; C:=HyperellipticCurve(f); J:=Jacobian(C);
O:=C![1,3,0]; Om:=C![1,-3,0]; O4:=C![4,300,1];
assert 25*(t^3-4)^2-f eq 16*(t^5-4)*(t-4);
G:=[(C!P)-O : P in [[-20,19308,1],[-2,12,1],[-1,15,1],[0,12,1],[1,9,1],[2,36,1],[4,300,1],[-1,93,2],[1,99,2],[-38,55764,5],[-34,18492,5],[2,4308,7],[-19,1395,9],[14,10740,11],[-20,81324,17],[-34,1050828,43],[-53,2441349,55]]]; Append(~G,Om-O);
print "COEFFICIENT 4 CONTROLS",#G;
print "HEIGHT4",HeightConstant(J);
A,phi,finite,complete:=MordellWeilGroup(J);
print "DECOMPOSITION",Invariants(A),"FLAGS",finite,complete;
print "IMAGES"; for i in [1..Ngens(A)] do print phi(A.i); end for;
if complete then
 gs:=[g @@ phi : g in G]; print "COORDINATES",gs;
 print "INDEX",Index(A,sub<A|gs>); print "TRACE", (3*(Om-O)-(O4-O)) @@ phi;
end if;
