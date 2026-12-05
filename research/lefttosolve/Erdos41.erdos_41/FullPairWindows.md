# Full pair sums and differences in translated windows

Let A be an integer B₃ set, with repetitions allowed in its original triple sums. Put S=A+A, D=A−A, taking endpoints from the whole set even when an output is very small. Write M_E(H)=max_t #(E∩[t,t+H]) for integer H≥0. For nonempty A and any H,R≥0,

    M_A(R) M_S(H) ≤ 3(H+R+1),
    (M_A(R)−1) (M_D(H)−1) ≤ 2(H+R+1).

The summands and difference endpoints need not be near either interval. For infinite A, both S and D have upper Banach density zero. Indeed let H tend to infinity with fixed R in the two inequalities and then use M_A(R)→∞. If C_A(H)≥cH^(1/3) eventually, take R=H. Every translated length-H interval contains O_c(H^(2/3)) points of S and D combined. This order is attained in windows anchored at zero. The distinct unordered pair sums from the A-points up to H/2 and the distinct positive differences from the A-points up to H each give Ω_c(H^(2/3)) points there. Each translated interval of H consecutive integers also contains a consecutive gap of length Ω_c(H^(1/3)) missing S and D simultaneously, by counting its complementary runs.

## The finite counting argument

For finite X⊂A in a width-R interval and Y⊂S in a width-H interval, choose one unordered pair for every y∈Y. For each site z=x+y, the B₃ condition fixes the triple multiset and gives at most three choices of distinguished x. Thus |X||Y|≤3(H+R+1).

The B₃ property implies uniqueness of unordered pair sums by padding both sides with a fixed element of A. It also gives a unique ordered pair (u,v) representing any nonzero d=u−v, by moving terms and applying pair-sum uniqueness. For Y⊂D without zero, map each x,d with x≠v to z=x+u−v. The B₃ condition fixes v and the unordered positive pair {x,u} at such a site, as proved for all sign orientations in [HarmonicSignedRows.lean](HarmonicSignedRows.lean). Thus there are at most two admissible inputs with that output. For fixed d there is at most one excluded x, giving (|X|−1)|Y|≤2(H+R+1). Removing a possible zero from the width-H interval gives the displayed general bound. In the special case of disjoint prefix and tail the distinguished old input is recovered uniquely. [PrefixDifferenceSpectrum.lean](PrefixDifferenceSpectrum.lean) checks this stronger multiplicity-one statement simultaneously for positive shifts, negative shifts and the zero shift.

## Mixed additive energy and sharp real or complex weights

For finite X⊂A and finite Y⊂S or Y⊂D let E(X,Y)=Σ_z r(z)², where r counts representations z=x+y with x∈X and y∈Y. In both cases

    E(X,Y) ≤ 3|X||Y|,    |X+Y| ≥ |X||Y|/3.

For sum inputs r≤3 everywhere. For difference inputs first exclude zero. Outside A one has r≤2. Every representation on A has x=v, since x+u=z+v with z∈A forces equality of the two unordered pairs. There are at most |Y| such inputs over all z∈A and each r(z)≤|X|. Writing m=|X|, n=|Y| and B=Σ_(z∈A)r(z), the sum of squares is ≤2mn+(m−2)B. If m≥2 this is ≤3mn. The cases m≤1 are immediate. If zero is now added to Y, it increases the energy by m+2Σ_(z∈X)r(z)≤m+2B, so the new energy is at most 2mn+mB+m≤3m(n+1). Cauchy–Schwarz gives the sumset estimate.

For any finitely supported complex f on A and g on the indicated pair set, write convolution on the integers and use counting-measure norms. The following constants are sharp on every fixed infinite B₃ set:

    ||f*g||₂² ≤ 3 ||f||₂² ||g||₂²                  if supp g⊂S,
    ||f*g||₂² ≤ 3 ||f||₂² ||g||₂²                  if supp g⊂D and g(0)=0,
    ||f*g||₂² ≤ (2+√2) ||f||₂² ||g||₂²             if supp g⊂D.

The first bound follows from the three-element fiber and Cauchy–Schwarz. In the difference case put a=|g(0)|, b=||g restricted off zero||₂. On sites outside A, the squared norm contributes at most 2b²||f||₂² by the two-element bound. On A the convolution equals g(0)f+Kf, with off-diagonal matrix K_(z,x)=g(z−x) and zero diagonal. Uniqueness of every nonzero difference gives ||K||_HS²=b². Its operator norm is at most b. The total is at most [2b²+(a+b)²]||f||₂². The largest eigenvalue of the matrix with rows (1,1) and (1,3) is 2+√2. With a=0 the coefficient is 3b². By Parseval the same results bound the circle integral of the squared product of trigonometric polynomials on the two frequency sets.

For sharpness choose n arbitrary A-points X and normalize f=1_X/√n. Set g(0)=a≥0 and g(d)=b/√(n(n−1)) on the nonzero differences from X. The squared convolution norm equals exactly

    (a+b√(1−1/n))² + (2−3/n)b².

At each z∈X the contribution to the value is (a+b√(1−1/n))/√n. Outside X, the positive inputs x,u give two identical terms when x,u,v are three distinct elements and one term when x=u≠v. These account respectively for n(n−1)(n−2) and n(n−1) ordered triples. All other A-points have zero contribution by pair-sum uniqueness. The norm of g is √(a²+b²). Taking n→∞ and a/b=√2−1 gives 2+√2. Taking a=0 gives 3. In the pair-sum case use constant g of norm one on X+X. The unnormalized squared energy equals 9 binom(n,3)+4n(n−1)+n: the cases of distinct, exactly two equal, and all equal produce multiplicities three, two and one, respectively. Dividing by n²(n+1)/2 gives a limit of 3. The indicator energy constant 3 is attained asymptotically by the same sum example and the nonzero-difference example.

The formal finite difference-window theorem is in [FullPairWindows.lean](FullPairWindows.lean), together with the signed fiber lemma and the discriminant identity underlying 2+√2. The Hilbert-space argument and the limits are mathematical deductions. The exact validator [verify_full_pair_windows.py](verify_full_pair_windows.py) checked 60,672 pairs of interval widths, 73,798 sum and 142,790 difference indicator energies, 21,330 signed-weight bounds, and the displayed extremizer counts on 237 finite B₃ sets. These results restrict the full pair space of any hypothetical positive-liminf set. They leave the unrestricted root open.
