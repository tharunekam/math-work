Q:=Rationals(); R<t>:=PolynomialRing(Q); a:=1; b:=3; r:=Q!b/a;
f:=9*a^2*t^6+16*a*b*t^5-50*a*b*t^3+16*a*b*t+9*b^2;
C:=HyperellipticCurve(f); J:=Jacobian(C); O:=C![1,3*a,0]; Om:=C![1,-3*a,0];
pts:=[[-1, 12, 1], [1, 6, 1], [-2, 15, 1], [2, 33, 1], [0, 9, 1], [3, 120, 1], [-5, 96, 1], [-1, 69, 2], [1, 75, 2], [-7, 72, 3], [1, 1182, 5], [-29, 29748, 5], [11, 4470, 7], [11, 3768, 9], [17, 520491, 38]]; G:=[(C!P)-O : P in pts]; Append(~G,Om-O);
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
