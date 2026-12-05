# Consecutive odd checks and a genus formula for collisions

Let a≥3 be odd, b=a+2, Q=2^m, and K=a(a+1)/2. The binary code has coordinates indexed by F_Q^× and power checks a,b. Its number of weight-four words is A4. This applies to every m, including degrees in which a or b is a nonunit modulo Q−1. The complete group and physical sheet action for consecutive exponents are established at commit ccb285504b5b45547170d103bb6d3cdecab2767e, runs/negative-sign/POSITIVE-RATIONAL-ALL-DEGREES.md. The pair-shape and boundary counting identity is in d688abb4a74292fd932cb29fe07e92e256613a0c, runs/negative-sign/codes/TWO-ZERO-WEIGHT-FOUR.md.

Use the physical ratio w, with inverse w⁻¹ having the same folded tag. Write Φ_j(w)=(1+w^j)/(1+w). Equal generic pair shapes have common output under

    R(w)=(1+w)^2 Φ_a(w)^b / Φ_b(w)^a.

Its degree is 2K. Let C be the smooth projective normalization of the closure of ordered pairs (w,v) satisfying R(w)=R(v) and v outside {w,w⁻¹}. This forms a single geometrically integral curve over F₂ by the action of the full binary flips and Alt_K on ordered distinct tags. Its degree over the output line is D=4K(K−1). Then

    g(C)=1+a(a−1)²,
    24 A4/(Q−1) = #C(F_Q) − 6(gcd(a,Q−1)−1) − 4 s_m,

where s_m counts the rational simple physical points above one outside w=0,∞. For example one can compute s_m as the degree of the gcd of w^Q+w with the squarefree polynomial
((1+w)^2 Φ_a(w)^b+Φ_b(w)^a)/w^a. All ordinary roots are simple from the explicit ramification description.

## The normalization genus

The geometric group on physical sheets is (F₂)^K ⋊ Alt_K. The action on Ω consists of all ordered pairs with distinct tags. Set E=4(K−1)(K−2), J=4(K−a)(K−a−1). At infinity every sheet is in an a-cycle, and no nonidentity inertia element fixes a label even if a is composite. The permutation conductor there is D(1−1/a). At one a pure a-cycle acts on folded tags with all other sheets fixed; each nonidentity inertia element fixes J ordered pairs, giving (D−J)(1−1/a). At zero there are the two central sheets interchanged by the wild involution and the remaining physical sheets in tame b-cycles. Tame and wild permutations commute, the tame index is b, and the wild quadratic jump one before the tame base change becomes jump b. Every element with a nontrivial tame part fixes zero allowed pairs. The pure flip has E fixed pairs. Averaging first across the inertia group and then across its positive lower groups gives zero-fibre conductor

    D−(D+E)/(2b)+(D−E)/2.

These three terms exhaust the ramification. Riemann–Hurwitz gives 2g−2 by subtracting 2D from their sum, giving the claimed genus.

## Boundary points and their contribution to the code

Put g_a=gcd(a,Q−1). For ordinary nonzero output, a pair of rational nonendpoint shapes gives the unique ratio of scales satisfying both power checks. Its Q−1 absolute scales and 24 ordered presentations recover the corresponding codewords. The finite exceptional fibres require normalization before counting rational branches.

* Above zero, exterior shapes in μ_a minus {1} are tame of index b. For exterior/exterior shapes the normalization branches solve a b-th-root leading-coefficient equation, exactly the absolute-scale compatibility for the vanished a-syndrome. Indeed, with A(w)=1+w^a and B(w)=1+w^b, one has R=A^b/B^a. At an exterior w the derivative A' is a unit and the residue ratio differs from a b-th power by (B(w)/B(v))^±a. Since a is coprime to b, the conditions and the numbers of rational solutions coincide. At equal or reciprocal shapes the diagonal and reciprocal branches are omitted from both counts. Mixed central/exterior labels have coprime indices 2 and b, giving one normalized branch for each ordered pair; there are 2(g_a−1) such branches. They lie outside the code shape set. The two central lifts are reciprocal to each other, so provide no allowed pair.
* At infinity the exterior/exterior pairs in μ_b minus {1} are all tame of index a. The same leading-coefficient argument reverses a and b and counts precisely the vanished b-syndrome boundary. All of its allowed rational branches are represented in the code.
* Above one, each endpoint w=0,∞ has index a with leading coefficient one in the respective local parameter, and all other points are simple. For each of four ordered pairs of endpoints, g_a branches have rational leading coefficient; one coincident or reciprocal branch is removed. This gives 4(g_a−1). Mixed endpoint/simple labels give 4s_m. Ordinary/ordinary labels contribute s_m(s_m−2), already counted through the unique nonzero scale. Removing just the endpoint terms yields the displayed formula.

## The (3,5) specialization

Here K=6, g(C)=13, s_m=6[3|m]; the six ordinary points above one are μ₇−{1}. The correction is 12[2|m]+24[3|m]. The zeta numerator of C is

    (1+2T²)(1−2T+2T²)³(1−T+2T²)²(1+2T+2T²)(1+T+2T³+4T⁴)³.

To verify the polynomial over the integers, the first 13 exact A4 values obtained by an independent pair-syndrome enumeration are 0,0,7,30,0,63,0,2550,9709,51150,180136,692055,2981524. The genus bound fixes the degree at 26. Apply the point correction and Newton's identities through coefficient 13, then l_(26−j)=2^(13−j)l_j gives the rest. Multiplication checks the listed factorization. Fresh extensions 14 and 15 have exact A4 of 10,780,014 and 45,578,897 from the raw pair counts, agreeing with the recurrence. The combined verifier regenerates the polynomial and evaluates it at any degree.

The (3,5) weight distribution is already in N. Boston and G. McGuire, *The weight distributions of cyclic codes with two zeros and zeta functions*, J. Symbolic Comput. 45 (2010), 723–733, doi:10.1016/j.jsc.2010.03.007. The genus and explicit boundary identity above also apply to every consecutive pair a,a+2.
