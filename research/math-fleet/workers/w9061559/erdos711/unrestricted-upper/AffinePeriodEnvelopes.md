# Scale-independent matching for directions in an affine arithmetic progression

**Theorem (written).** There is an absolute constant C such that, for every M≥1 and every pair of positive integers a,b, any family of independently placed integer arithmetic progressions with distinct steps from

    {a+bi : 0≤i<M}

admits distinct representatives if every progression has at least C M^(1/3) terms. Neither a nor b enters the constant or the threshold. There is no restriction on the starts or on their separation. The same conclusion holds on a single sufficiently large cyclic modulus by FiniteModulus.md. In particular a family in an affine envelope with M≤n^(1−δ) and steps at most n has an arbitrary-phase polynomial saving δ/3 in the sufficient length exponent; at the associated common-interval scale this is 4/3−δ/3. This is a structured result, not the unrestricted prize theorem.

We use the written variable-degree midpoint and complementary-divisor estimates of UniformFourThirds.md and UnboundedProgressionExpansion.md. The following proof removes the subpower loss of the earlier sparse-family estimate for this structured envelope, even for extremely large ambient step sizes.

## 1. Exact signed-residue compression

Let A support L-term progressions of distinct positive directions D. Choose an integer modulus Q and a unit v modulo Q. For a subfamily let h_d in [1,W] be the absolute value of a signed representative of vd modulo Q. Suppose these magnitudes are distinct and (L−1)W<Q. Reverse the projected row when its sign is negative, so that its ordered projected sites have positive step h_d.

After a common cut c, use representatives in [0,Q) of the projected sites minus c. For each row exactly Q−(L−1)h_d of the Q possible cuts retain an ordinary length-L progression: these are precisely the cuts for which the first lifted point plus (L−1)h_d is <Q. The lifted support at every cut has at most |A| sites. If E_Z(W,L,B) holds (the uniform integer expansion assertion |D'|≤B|A'| for these parameters, with B allowed real), applying it at each cut and averaging gives the exact inequality

    Σ_d [1−(L−1)h_d/Q] ≤ B |A|.

The distinctness requirement can be relaxed to multiplicity at most μ for any magnitude: split the original family into μ classes with distinct magnitudes and add the same estimate. No primality of Q is required; invertibility of v and the positive representative condition suffice. This is separate from the empty-gap lift, which preserves the entire family at a potentially larger modulus.

## 2. Primitive directions and the large-scale branch

Write g=gcd(a,b). Every row stays in its own residue class modulo g; within each class translate by its residue representative and divide by g. Its direction belongs to the primitive affine envelope with a/g,b/g. The site sets of different classes are disjoint. It therefore suffices to prove the matching assertion for gcd(a,b)=1. All arguments below apply to an arbitrary Hall subfamily, not necessarily the full envelope.

Fix a sufficiently large absolute C0 and let L be the smallest even integer ≥C0 M^(1/3). Truncate all rows to L terms. The case L≥M follows from Hall immediately. For the remaining proof M can be assumed sufficiently large in terms of the fixed C0.

Put Q=a+bM. Since gcd(b,Q)=1, multiplication by v=b^(-1) modulo Q sends the direction a+bi to i−M. Thus the signed magnitudes are exactly M−i and distinct. If Q≥2(L−1)M, every row has at least half its cuts retained. Apply Section 1 with W=M and the earlier arbitrary-start expansion estimate

    B ≪ √M/L^(3/2) + M^(1/3)/L.

With C0 sufficiently large B<1/2. Consequently a subfamily of r rows has r/2≤B|A|, and in particular cannot be Hall-deficient. This branch needs no upper bound on the step sizes.

## 3. Smaller-scale branch: affine divisor moments

Assume now Q<2(L−1)M. In particular every direction is ≤Q=O(C0 M^(4/3)). Divide the primitive affine envelope into dyadic bands (X/2,X], where X is a power of two (including X=1). Write W_X for the number of envelope terms in a nonempty band, not just the selected terms. The indices in a band are consecutive. Every divisor h of a term is coprime to b. Consequently h divides at most W_X/h+1 envelope terms in the band. For distinct terms e=a+bi and f=a+bj,

    gcd(e,f) divides i−j.

In particular their gcd is ≤W_X−1. Below abbreviate W=W_X and S(e)=Σ_{h|e}1/h.

For a fixed positive integer t, expand S(e)^t by ordered divisor tuples. With l=lcm(h_1,...,h_t), the common-divisibility count is ≤W/l+1 (zero if l is not coprime to b). Hence

    Σ_{e in envelope band} S(e)^t
       ≤ W ζ(1+1/t)^t + (Σ_{h≤X}1/h)^t.                 (1)

Here l≥(h_1...h_t)^(1/t), giving the convergent first series. The second term follows by discarding the common-divisibility condition. Also, grouping distinct ordered pairs by their actual gcd gives

    Σ_{e≠f in envelope band} τ(gcd(e,f))^t
       ≤ 4W² Σ_{h≥1} τ(h)^t/h² ≪_t W².                 (2)

Indeed h≤W−1 and the number of pairs with that gcd is at most (W/h+1)^2≤4W²/h². Convergence follows from the divisor-factor argument in UniformFourThirds.md.

Consider only large bands, W≥(log(2M))^10. Since X≤2Q=O(C0 M^(4/3)), for sufficiently large M (depending on fixed C0) the second term of (1) is O(W) for t=2 and t=8, with absolute constants. Thus both moments are O(W). For any r selected rows in a large band, Hölder gives

    A0 := r^(-1) Σ_{e selected} S(e) ≪ (W/r)^(1/2).     (3)

For B0(e,f)=Σ_{h|e,h≤4L} gcd(h,f)/h, the elementary complementary-divisor majorant is B0(e,f)≤S(e)τ(gcd(e,f)). Cauchy applied to its fourth power over the distinct pairs of the envelope, using (1) and (2) with t=8, bounds that fourth moment by O(W²). Hölder on the selected pairs now gives

    Σ_{e≠f selected} B0(e,f) ≪ r²(W/r)^(1/2).

On the diagonal the truncated sum B0(e,e) is at most 4L, since every summand equals one. We retain this truncation; using an untruncated divisor function on the diagonal would not be justified by (2). Therefore

    Σ_{e,f selected} B0(e,f) ≪ r²(W/r)^(1/2) + rL.       (4)

## 4. Actual row-pair multiplicities and variable union size

For a fixed selected row e, a divisor h|e divides at most 2W/h other terms in its envelope band, because their indices differ by a nonzero multiple of h. Hence

    Σ_{f selected, f≠e} gcd(e,f)^2
       ≤ Σ_{h|e} h² (2W/h)
       = 2W e S(e) ≤ 2X² S(e).                         (5)

This bounds the actual, not just congruence-compatible, two-site multiplicity after the usual fold. Namely reduce each selected row's start modulo XL and take its L consecutive ordinary sites. They lie in [0,2XL), and their union has s'≤2s sites where s is the size of the original global Hall-subfamily union. Their actual two-site multiplicity R(u,w) satisfies

    Σ_{u≠w} R(u,w)^2 ≪ rL² A0.

To see this, its diagonal row contribution is rL(L−1). A distinct row pair contributes its intersection size times that size minus one, bounded by O((L/X)^2 gcd(e,f)^2), because intersection sites are lcm-spaced and the span is 2XL. Sum (5) over e. This is the true-fibre estimate used in the midpoint pruning, independent of the size of s'.

Set α=r/s'. If αL is below a sufficiently large absolute constant, α≪1/L already. Otherwise prune low-degree sites at threshold αL/K and high actual two-site multiplicities at a constant times A0, as in UniformFourThirds.md. There are ≫rL² same-parity endpoint triples after pruning, each with ≫αL choices of the left row. The output (d,x,w) determines the original endpoint u=2x−w and has O(A0) middle-row preimages. Cauchy on the residue energies gives

    r α L³ ≪ A0 E(V).

The diagonal of E(V) is ≤r s'. Averaging each of its off-diagonal endpoints over its ≥αL/K incident rows and using the complementary-quotient bound for a span 2XL yields

    E(V) ≪ r s' + α^(-2) Σ_{e,f selected} B0(e,f).

In this argument the outer quotient is ≤4L, so exactly the cutoff in B0 is valid; the sign-strip and endpoint-count bounds differ from the earlier XL-span proof by absolute factors only. These steps are unchanged from the variable-degree estimate in UnboundedProgressionExpansion.md, with (5) replacing its initial gcd estimate.

Substituting (3) and (4), dividing by rα, and using r≤W and s'=r/α now gives

    L³ ≪ W α^(-2) + W α^(-3) + L (W/r)^(1/2) α^(-3).

At least one of these terms must dominate a fixed fraction of L³. With r≥1 and the low-degree case included, it follows that

    r/s ≤ 2α ≪ 1/L + W^(1/2)/L^(3/2)
                 + W^(1/3)/L + W^(1/6)/L^(2/3).          (6)

No condition L≤r was used. In particular the diagonal term in (4) is accounted for even in a small selected subfamily of a large envelope band.

## 5. Summing bands on the same support

For every fixed θ>0 the affine envelope satisfies

    Σ_{X:W_X>0} W_X^θ ≪_θ M^θ.

If a>bM, all terms lie in an interval with ratio <2, meeting at most two dyadic bands. Otherwise the largest term is <2bM. The terms ≤2b number at most two, and for X>2b the envelope count is ≤1+X/(2b)≪X/b. The geometric series up to 2bM proves the assertion. In the smaller-scale branch there are also O(log(2M)) nonempty bands, since Q=O(C0 M^(4/3)) and C0 is fixed.

All small bands W_X<(log(2M))^10 together contribute at most O(log^11(2M)) selected directions. Since s≥L, their total ratio to s tends to zero. Sum (6) over the remaining bands, always with the same original support s. The total ratio of selected directions to s is at most

    O(log(2M)/L)
      + O(M^(1/2)/L^(3/2) + M^(1/3)/L + M^(1/6)/L^(2/3))
      + O(log^11(2M)/L).

At L≥C0 M^(1/3) the first and last terms tend to zero, as does the term M^(1/6)/L^(2/3) (it has factor M^(−1/18)). The remaining two terms are O(C0^(−3/2)+C0^(−1)). Choose C0 large enough to make this sum <1 for all sufficiently large M. The moment constants in Sections 3–4 are absolute once M is large relative to the fixed C0, since then log(2X)≪log(2M) with absolute constant. The same C0 can satisfy the large-scale branch.

Thus no Hall-deficient subfamily exists. Enlarge the final length constant for the finitely many smaller M, which are trivial at length M. Applying Hall proves the theorem, including the earlier division by g. For the cyclic assertion at fixed n with directions at most n and all rows of length k≥C M^(1/3), choose modulus >max(n,n(n−1)). Any deficient cyclic family has at most n−1 occupied sites and the simultaneous gap lift from FiniteModulus.md gives an integer violation, a contradiction.

## 6. Verification and limitations

check_affine_periods.js performs exact integer tests of the affine gcd restriction, common-divisor frequency, rowwise gcd-square bound, truncated complementary-divisor majorant, second-moment divisor expansion, and the signed-residue transfer with all cuts at moderate moduli and boundary cuts for huge signed offsets. It includes nonprimitive, noninvertible and long-arc controls. The receipt records execution of the exact source; the fixed higher moments and asymptotic proof are written arguments, not consequences of the finite tests.

The theorem is independent of phase assumptions and the ambient integer magnitude. It is a structured improvement and does not improve the unrestricted n^(4/3)/log^(1/3)(2n) all-divisor bound. In particular covering [1,n] by narrow affine envelopes and summing their cube-root costs does not give a polynomial improvement for the full direction set. The open modular child requires every direction family at its integer-power budget. No Lean/stock verdict or historical novelty is asserted here.
