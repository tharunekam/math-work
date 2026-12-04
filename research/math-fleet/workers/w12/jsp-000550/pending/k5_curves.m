// JSP-000550 / Erdos 677, length-five genus-two experiment.
// Prepared from our centered-product discriminant calculation.
// NOT EXECUTED in the current environment; no certificate is claimed.
// A true completeness flag is required for EACH of the seven curves.
// Even success here would settle only k=5, not the original all-k problem.

SetColumns(120);
Q := Rationals();
Z := Integers();
R<X> := PolynomialRing(Q);
ratios := [ <1,2>, <1,3>, <1,4>, <1,6>, <1,12>, <2,3>, <3,4> ];
all_complete := true;
all_disjoint_product_solutions := [];
all_lcm_counterexamples := [];

for ab in ratios do
    a := ab[1]; b := ab[2];
    A := a*X^5-b;
    B := -5*(a*X^3-b);
    C0 := 4*(a*X-b);
    f := 9*a^2*X^6+16*a*b*X^5-50*a*b*X^3+16*a*b*X+9*b^2;
    assert f eq B^2-4*A*C0;
    assert Degree(GCD(f,Derivative(f))) eq 0;
    C := HyperellipticCurve(f);
    printf "BEGIN_RATIO a=%o b=%o genus=%o\n", a,b,Genus(C);
    pts, complete, height := PointsGenus2(C : Fast := true);
    printf "POINTS_COMPLETE=%o SEARCH_HEIGHT=%o\n",complete,height;
    print pts;
    all_complete := all_complete and complete;
    seen := {};
    for pt in pts do
        if pt[3] eq 0 then continue; end if;
        r := pt[1]/pt[3];
        if r le 1 or a*r^5 ge b then continue; end if;
        p := Numerator(r); q := Denominator(r);
        AA := a*p^5-b*q^5;
        BB := -5*(a*p^3-b*q^3);
        CC := 4*(a*p-b*q);
        DD := BB^2-4*AA*CC;
        assert AA ne 0;
        if DD lt 0 then continue; end if;
        disc_ok, disc_root := IsSquare(DD);
        if not disc_ok then continue; end if;
        for sign in [-1,1] do
            zz := Q!(-BB+sign*disc_root)/(2*AA);
            if zz le 0 or Denominator(zz) ne 1 then continue; end if;
            scale_ok, d := IsSquare(Z!zz);
            if not scale_ok then continue; end if;
            n := d*q-3; m := d*p-3;
            if n lt 0 or <n,m> in seen then continue; end if;
            Include(~seen,<n,m>);
            pn := &*[Z | n+i : i in [1..5]];
            pm := &*[Z | m+i : i in [1..5]];
            assert a*pm eq b*pn;
            if m lt n+5 then
                printf "OVERLAPPING_PRODUCT_SOLUTION n=%o m=%o\n",n,m;
                continue;
            end if;
            Append(~all_disjoint_product_solutions,<a,b,n,m>);
            ln := Z!1; lm := Z!1;
            for i in [1..5] do
                ln := LCM(ln,n+i); lm := LCM(lm,m+i);
            end for;
            printf "DISJOINT_PRODUCT_SOLUTION n=%o m=%o L1=%o L2=%o\n",n,m,ln,lm;
            if ln eq lm then Append(~all_lcm_counterexamples,<n,m,5,ln>); end if;
        end for;
    end for;
    printf "END_RATIO a=%o b=%o complete=%o\n",a,b,complete;
end for;

printf "ALL_SEVEN_COMPLETE=%o\n",all_complete;
printf "DISJOINT_PRODUCT_SOLUTIONS=%o\n",all_disjoint_product_solutions;
printf "LCM_COUNTEREXAMPLES=%o\n",all_lcm_counterexamples;
if all_complete then
    if #all_lcm_counterexamples eq 0 then
        print "K5_CAS_EXCLUSION_ONLY: all seven curves complete; no k=5 LCM counterexample.";
    else
        print "WITNESS_FOUND: independently verify the displayed original-statement counterexample.";
    end if;
else
    print "INCOMPLETE: this output does not exclude rational points above the search heights.";
end if;
