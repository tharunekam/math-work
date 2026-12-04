# The unramified quadratic twist in coefficient-six class 3

Let \(H(T)=T^6+32T^5-900T^3+2592T+26244\), \(K\) its degree-15 pair field, \(H=QV\) its monic quadratic and quartic factors over \(K\), and \(\delta_m\) the pair norm of root mask \(m\). The possible root class 3 gives the quartic \(C_3:w^2=V(T)/\delta_3\). Its squareclass is nontrivial in \(K\) and positive at all three real embeddings. Every completion above \(S=\{2,3,5,7,71,2141\}\) contains a square root of \(\delta_3\). At primes outside \(S\) the element is a unit because it is a product of conjugates of root-field \(S\)-units. Thus \(K(\sqrt{\delta_3})/K\) is a nontrivial everywhere-unramified quadratic extension, splitting at every \(S\)-prime and real place. By the unramified Artin map, the \(S\)-ideal class group of the pair field has even order. This conclusion is unconditional.

At finite places in \(S\), the transcript gives explicit local square evaluations of the quartic. At any remaining place of nonsplit character it is an unramified twist of a good genus-one curve. Its smooth special fiber has a finite-field point by the genus-one Weil bound. Hensel lifting gives a local point. Split and real places have points at infinity. Hence the quartic is everywhere locally soluble over \(K\). The extension defined by \(\delta_3\) is distinct from each quadratic subfield of the sextic splitting field over \(K\), as verified by square tests against the discriminants of \(Q,V\) and their product.

## The shared 2-Selmer groups

Write \(E_m\) for the Jacobian of \(w^2=V(T)/\delta_m\), with \(\delta_0=1\). These curves have the same 2-torsion module. The masks satisfy \(40\mathbin{\mathtt{xor}}43=3\), so \(E_{40},E_{43}\) differ by the same quadratic twist as \(E_0,E_3\). At residue characteristic two and all bad places the character is split. At good odd places unramified twisting preserves good reduction, and the local Kummer image is exactly the unramified subgroup of the common 2-torsion cohomology. Indeed rational local points modulo two identify with the special fiber modulo two, and the unramified cohomology has the same size. Thus, as actual subspaces of the common cohomology group,
\[
 \operatorname{Sel}_2(E_0/K)=\operatorname{Sel}_2(E_3/K),\qquad
 \operatorname{Sel}_2(E_{40}/K)=\operatorname{Sel}_2(E_{43}/K).
\]

Each pointed model has two known independent controls \(B_m,P_m\) from the 173-adic proof. The fiber involution is \(R\mapsto B_m-R\). Its four fixed points are the four roots of \(V\), giving the same nonzero Kummer class \(b\) for every \(B_m\). There is no rational 2-torsion, since the quartic root stabilizer acts through the full symmetric group. The four slopes of the tangents defining halves of \(P=(u,v)\) on \(Y^2=X^3+AX^2+DX+F\) solve
\[
 l^4-2(A+3u)l^2-8vl+(A+u)^2-4(D+Au+u^2)=0.
\]
A field root determines the half abscissa \((l^2-A-u)/2\), and each proposed half is checked by doubling. On \(E_0,E_{40}\) there is a half \(H_m=P_m/2\). On \(E_{43}\) there is a half \(H_{43}=(B_{43}+P_{43})/2\). No nonzero binary sum of \(B_m,H_m\) has a further field half on its own model.

The four classes \(b,h_0,h_{40},h_{43}\), where \(h_m=\kappa_m(H_m)\), are independent in the shared \(H^1(K,E[2])\). In the cubic algebra use the short-form root \(r\) of \(r^3-c_{4,0}r/48-c_{6,0}/864\). For each elliptic model let \(s_m=(c_{6,m}c_{4,0})/(c_{4,m}c_{6,0})\); its short-form root is \(s_mr\). The four Kummer representatives are thus \(X+a_{2,m}/3-s_mr\) at the indicated points. Each has norm equal to the square of its ordinate. The four independent finite-field character rows in receipt.txt, at primes 37, 61 and 83, test these explicit representatives where all reduced elements are nonzero. The choice of signs of the square roots of the twisting scalars leaves the 2-torsion identification unchanged.

In particular the class-3 Selmer group contains \(b,h_0\), and the class-43 Selmer group contains \(b,h_{40},h_{43}\). The last shows that elementary 2-descent on class 43 cannot supply a rank upper bound of two. Its actual rank could exceed two. For class 3 the quartic represents \(b\) in the twisted Selmer group: after adjoining \(\sqrt{\delta_3}\) its descent involution on the untwisted curve is \(R\mapsto B_0-R\). If \(2U=B_0\), the map \(R\mapsto 2R-B_0\) has covering Kummer cocycle \(gU-U\). Solubility over \(K\) is equivalent to \(b\) belonging to the twisted Mordell–Weil Kummer image. [Explicit norm and Kummer correspondence](../../ratio12/ANCHORLESS_SELMER.md)

## The three natural quaternion tests

Put \(a_m=T(H_m)\), of degree 15 for each of the three pointed models. Their respective origin abscissas \(b_m\) in the original coordinate are \(0,-9/10,-16/3\). Set \(\chi_m=\delta_3/\delta_m\), choosing the equivalent squareclass representatives in the code. The three cyclic algebras
\[
 \left(\chi_m,\frac{T-a_m}{T-b_m}\right),\qquad m=0,40,43,
\]
are unramified on \(C_3\). Over \(K(\sqrt{\chi_m})\), the divisor of the rational function is the norm of the difference of the point above \(a_m\) and the chosen origin above \(b_m\). Its image by the Brauer-to-cohomology map is represented by that difference on the nontrivial character coset, viewed in the twisted Picard group. For the known genuine twisted Selmer partner \(h_0\), this represents its torsor class in \(H^1(K,E_3)\).

At good odd places, when \(T,a_m\) are integral and have different residues, \(T-a_m\) is a unit. When they agree, the nonsplit local character forces a common residue root of \(V\); otherwise the two quartic values would have the same nonzero squareclass. The root is simple, and the difference of the two quartic values divided by a unit representative of \(\delta_m\) is a quadratic norm. Consequently \(v(T-a_m)\) is even in this case. The same argument holds for \(b_m\). At a nonintegral \(a_m\) with integral \(T\) the valuation is \(v(a_m)\). If \(T\) is nonintegral, the monic quartic forces \(\delta_3\) locally square, and a nonsplit \(\chi_m\) then forces both comparison abscissas integral, giving valuation zero for their ratio. At a nonsplit good place with a nonintegral comparison abscissa, \(T\) must therefore be integral. Factoring the denominators of both comparison abscissas and evaluating those fixed bits gives outside-\(S\) total zero for all three algebras.

All three characters are positive at every real place. At the finite places over \(S\), the first character is everywhere split. The other two can be nonsplit only above seven. For root mask 3 the complete signed integral-center cells in the earlier bad-seven calculation can have finite slopes \(t\equiv0,2,4\bmod7\), or integral reciprocal slope \(1/t\equiv0\bmod7\). The field-square test on every signed cell is recorded. At all pair-field primes above seven simultaneously, diagonal.gp refines these rational cylinders until the quartic is nonsquare at a place or both numerator and denominator squareclasses stabilize at all relevant places. The perturbation valuation bound is strict. All surviving cells have triple Hilbert bit zero. Hence none of these three quaternion reciprocity tests excludes any original rational direction with root mask 3. In particular the Cassels–Tate pairing of \(b\) with the explicit independent partner \(h_0\) vanishes. Other Selmer classes or higher descents remain open.

## Replay

Use PARI/GP 2.17.2 in this directory. Check that stderr is empty.

    sha256sum -c MANIFEST.sha256
    gp -fq -s 512M ../../next-ratio/fields.gp ../../next-ratio/local.gp ../pair.gp anchor_basis.gp mask3sel.gp branch_subfields.gp root7.gp diagonal.gp > /tmp/c6-mask3-replay.txt
    cmp /tmp/c6-mask3-replay.txt receipt.txt

The packet establishes everywhere-local solubility, the unramified twist, explicit independent cohomology classes and their stated membership, plus the three symbol calculations. The existence of a \(K\)-point on \(C_3\) and of an original disjoint collision on it remain undecided.
