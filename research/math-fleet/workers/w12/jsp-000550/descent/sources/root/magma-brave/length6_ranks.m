// Exact length-six quotient models, fresh default rigorous class-group policy.
P<X,Y,Z> := ProjectiveSpace(Rationals(),2);
F := func<t | (t-Z)*(t-9*Z)*(t-25*Z)>;
for ab in [[1,2],[1,5],[1,10],[2,5]] do
    C := Curve(P,ab[1]*F(Y)-ab[2]*F(X));
    assert IsNonsingular(C);
    E,phi := EllipticCurve(C,C![1,1,1]);
    lo,hi := RankBounds(E);
    T,mp := TorsionSubgroup(E);
    print "LENGTH6",ab,"rank",lo,hi,"torsion",Invariants(T),"model",aInvariants(E);
end for;
print "LENGTH6_COMPLETE";
