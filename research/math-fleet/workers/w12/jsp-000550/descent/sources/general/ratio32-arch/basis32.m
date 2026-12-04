Q:=Rationals(); R<t>:=PolynomialRing(Q);
f:=36*t^6+96*t^5-300*t^3+96*t+81;
C:=HyperellipticCurve(f); J:=Jacobian(C);
O:=C![1,6,0]; Om:=C![1,-6,0]; O3:=C![3,150,2];
assert 25*(2*t^3-3)^2-f eq 16*(2*t^5-3)*(2*t-3);
G:=[(C!P)-O : P in [[-21,51945,1],[-2,39,1],[-1,15,1],[0,9,1],[1,3,1],[2,57,1],[-1,66,2],[1,78,2],[3,150,2],[-5,1266,4],[-5,4782,8],[-31,114834,10],[-23,51582,10],[13,3870,12]]]; Append(~G,Om-O);
print "COEFFICIENT 3/2 MODEL AND CONTROLS",#G;
A,phi,finite,complete:=MordellWeilGroup(J);
print "DECOMPOSITION",Invariants(A),"FLAGS",finite,complete;
print "IMAGES"; for i in [1..Ngens(A)] do print phi(A.i); end for;
if complete then
  gs:=[g @@ phi : g in G]; print "COORDINATES",gs;
  print "INDEX",Index(A,sub<A|gs>);
  print "TRACE", (3*(Om-O)-(O3-O)) @@ phi;
end if;
