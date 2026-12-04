Q:=Rationals(); R<t>:=PolynomialRing(Q); a:=3; b:=4; r:=Q!b/a;
f:=9*a^2*t^6+16*a*b*t^5-50*a*b*t^3+16*a*b*t+9*b^2;
C:=HyperellipticCurve(f); J:=Jacobian(C); O:=C![1,3*a,0]; Om:=C![1,-3*a,0];
pts:=[[-1, 21, 1], [1, 3, 1], [-2, 60, 1], [2, 84, 1], [0, 12, 1], [6, 2268, 1], [-1, 87, 2], [1, 105, 2], [4, 420, 3], [-14, 17124, 5], [-4, 4020, 7], [18, 10668, 17], [-20, 153948, 19]]; G:=[(C!P)-O : P in pts]; Append(~G,Om-O);
AR:=C![b,5*(a*b^3-b*a^3),a]; Tr:=3*(Om-O)-(AR-O);
assert 25*(a*t^3-b)^2-f eq 16*(a*t^5-b)*(a*t-b);
print "MODEL",a,b,"POINTS",pts,"HEIGHT",HeightConstant(J);
A,phi,finite,complete:=MordellWeilGroup(J);
print "GROUP",Invariants(A),"FLAGS",finite,complete;
print "BASIS", [phi(A.i):i in [1..Ngens(A)]];
if complete then
 vs:=[g @@ phi:g in G]; print "COORDS",[Eltseq(v):v in vs];
 print "INDEX", Index(A,sub<A|vs>); print "TRACE", Eltseq(Tr @@ phi);
end if;
