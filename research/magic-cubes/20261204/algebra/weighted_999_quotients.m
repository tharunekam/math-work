// Rank bounds only, one index per call if required by the calculator time limit.
Q:=Rationals(); P<X>:=PolynomialRing(Q);
base:=[14,126,183]; second:=[140,168,207];
for ijk in [[1,2,3],[1,3,2],[2,3,1]] do
    i,j,k:=Explode(ijk);
    g:=base[j]^3-base[i]^3; h:=base[k]^3-base[i]^3;
    C:=HyperellipticCurve(X^6+(4*h-2*g)*X^3+g^2);
    print "chart",ijk,"model",C;
    for col in [base,second] do
        z:=Q!(col[i]*col[j])/col[k]; w:=2*col[i]^3+g-z^3;
        assert w^2 eq z^6+(4*h-2*g)*z^3+g^2;
        print "known",C![z,w,1];
    end for;
    J:=Jacobian(C);
    lo,hi:=RankBounds(J);
    print "rank bounds",lo,hi;
    if hi le 1 then
        pts,complete:=PointsGenus2(C:Fast:=true);
        print "complete",complete,"points",pts;
    end if;
end for;
