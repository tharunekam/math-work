Q:=Rationals(); R<t>:=PolynomialRing(Q);
for ab in [[1,2],[1,5],[1,10],[2,5]] do
 a:=ab[1]; b:=ab[2]; r:=Q!b/a;
 E:=EllipticCurve([Q!0,-8*a*b,0,5*a^2*b^2,a^2*b^2*(9*b^2+32*a*b+9*a^2)]);
 toE:=func<l,h | E![a^2*(2*r*(h+r)+3*r*l)/l^2,
   a^3*((((2*r*(h+r)+3*r*l)/l^2)^2-4*r^2)*l-3*r*((2*r*(h+r)+3*r*l)/l^2)-6*r^3)/(2*r),1]>;
 bx:=9/4+8*r; B:=E![a^2*bx,a^3*(-3*bx/2-3*r^2),1]; Pr:=toE(r,2*(r^2-r));
 tr:=2*B-Pr;
 A,phi,finite,complete:=MordellWeilGroup(E);
 print "LENGTH6",ab,"MODEL",aInvariants(E),"FLAGS",finite,complete,"GROUP",Invariants(A);
 print "BASIS",[< (phi(A.i))[1],(phi(A.i))[2] > : i in [1..Ngens(A)]];
 if complete then print "TRACE",tr @@ phi; end if;
 print "SILVERMAN",SilvermanBound(E);
end for;
