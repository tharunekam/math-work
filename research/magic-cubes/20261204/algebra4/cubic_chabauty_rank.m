// Fixed six positive cube roots. No conditional class-group options are set.
Q := Rationals();
Qx<x> := PolynomialRing(Q);
a := Q!721;
B := Q!142274;
C := HyperellipticCurve(x^6+B*x^3+a^2);
J := Jacobian(C);
K<c> := NumberField(x^3-a);
d := K!(B/a-2);
E<X,Y,Z> := EllipticCurve([K!0,K!9,K!0,-6*d,d^2]);
T := E![0,d,1];
assert Order(T) eq 3;
pts := [];
for v in [[2,9,33],[15,16,34]] do
    q := Q!(v[1]*v[2])/v[3];
    w := 2*v[1]^3+a-q^3;
    assert w^2 eq q^6+B*q^3+a^2;
    z := q/c;
    u := z+1/z;
    h := (w/a)*(z+1)/z^2;
    assert h^2 eq (u+2)*(u^3-3*u+B/a);
    P := E![d/(u+2),d*h/(u+2)^2,1];
    assert u^3-3*u eq q^3/a+a/q^3;
    Append(~pts,P);
    print "exact K point",P,"rational image",q^3/a+a/q^3;
end for;
print "unconditional Jacobian 2-Selmer rank upper computation";
print "rank bound",RankBound(J);
