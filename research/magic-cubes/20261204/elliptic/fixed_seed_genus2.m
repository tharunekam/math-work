// Default seed: rows of cube roots (2,9,33) and (15,16,34), of difference 3367.
// Alternate seed: replace by [[51,72,115],[162,165,178]].
seed := [[2,9,33],[15,16,34]];
// The three choices [1,2,3],[1,3,2],[2,3,1] give the three paired-coordinate covers.
idx := [1,2,3];
Q := Rationals(); P<X> := PolynomialRing(Q);
function PositiveCubeRoot(t)
    if t le 0 then return false,Q!0; end if;
    n := Iroot(Numerator(t),3); d := Iroot(Denominator(t),3);
    root := (Q!n)/d;
    return root^3 eq t,root;
end function;
seed := [[Q!row[i]:i in idx]:row in seed];
a := seed[1][2]^3-seed[1][1]^3;
b := seed[1][3]^3-seed[1][1]^3;
C := HyperellipticCurve(X^6+(4*b-2*a)*X^3+a^2);
for row in seed do
    pos := row[1]^3; z := row[1]*row[2]/row[3]; w := 2*pos+a-z^3;
    assert row[2]^3 eq pos+a and row[3]^3 eq pos+b;
    assert w^2 eq z^6+(4*b-2*a)*z^3+a^2;
    print "known quotient point",C![z,w,1];
end for;
lower,upper := RankBounds(Jacobian(C)); print "rank bounds",lower,upper;
pts,complete := PointsGenus2(C:Fast:=true);
print "quotient point count",#pts,"complete",complete;
starts := {};
for T in pts do
    if T[3] eq 0 then continue; end if;
    z := T[1]/T[3]; w := T[2]/T[3]^3;
    pos := (w-a+z^3)/2;
    ok1,x := PositiveCubeRoot(pos); ok2,y := PositiveCubeRoot(pos+a);
    ok3,v := PositiveCubeRoot(pos+b);
    if ok1 and ok2 and ok3 and x*y eq z*v then
        Include(~starts,pos);
        roots := seed[1] cat seed[2] cat [x,y,v];
        if #Seqset(roots) eq 9 then print "NEW WITNESS ROOTS",roots; end if;
    end if;
end for;
print "finite positive translation starts recovered",starts;
