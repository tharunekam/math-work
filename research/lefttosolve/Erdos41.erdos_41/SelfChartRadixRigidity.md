# Rigidity and dimension of the modular charts read from one true integer row

Let A⊂N be an ordinary B₃ set with |A∩[0,H]|≥cH^(1/3) for every sufficiently large H. Fix a large prime p. For every integer radix b in [p/8,p/6] take the digits D_b(x)=(x mod b, floor(x/b) mod b, floor(x/b²)) of the same labelled sites 0≤x<floor(p/8)³. This gives a genuine B₃ subset of F_p³ for each b: coordinate triple sums do not reach p, so any equality implies an integer equality of the original sites.

There are Ω_c(p) affinely inequivalent charts when the site correspondence is fixed. More strongly, fix a fraction s>0 and an integer error K≥0. Even recovery of the middle digit of the second chart by a single affine functional of the first, to residue error at most K on an s fraction of the row at each of three scales specified below, requires

    |u b−v d| ≤ C

for the two radices b,d, with 1≤u,v≤C. Here and below constants may depend on c,s,K, independently of p. Consequently any fixed b admits only O(1) approximately compatible d. An exact affine change of all the digits, label by label, is a special case. A compatibility graph obtained by allowing the approximate functional in either direction still has bounded degree, since the necessary relation is symmetric up to interchanging bounded positive coefficients. A greedy independent set gives the claimed linear count.

## Three scales force a rational relation

Call a site good if the circular residue distance from its d-middle digit to the proposed affine functional of its b-digits is ≤K. In each of the prefixes ending at H₁=floor(p/16), H₂=floor(Lp), H₃=floor(p²/100), assume at least a fraction s of its A-sites are good. The number L is a sufficiently large constant depending on c and s. For large p these prefixes are in increasing order, and at all three heights the two highest digits are zero, since p²/100<(p/8)². Write f_b(x)=floor(x/b) there. The proposed affine relation is

    f_d(x) = α (x mod b) + β f_b(x) + w + e(x) in F_p,   |e(x)|≤K.

At the first scale both middle digits vanish. If α≠0, the distinct old residues x in this range can meet the error condition for at most 2K+1 sites. This contradicts their increasing number. Hence α=0, and w has an integer representative in [−K,K].

Any ordinary interval J of length W contains O((W+1)^(1/3)) A-sites by the count of its distinct unordered triple sums. Choose L so that the good population at H₂ exceeds the total number below b. Thus some good site there has u=f_b(x) between 1 and O(L). At that site let v be the bounded integer congruent to uβ given by f_d(x)−w−e(x). For every good site at H₃ we have

    u f_d(x)−v f_b(x) = u(w+e(x)) in F_p.

Set λ=b/d and η=uλ−v. In ordinary real arithmetic |f_d(x)−λ f_b(x)|≤1+λ. Therefore η f_b(x) is within a bounded distance of an integer multiple of p. There are only boundedly many possible multiples, because |η| is bounded and f_b(x)=O(p). For η≠0 all good x belong to a bounded union of ordinary intervals of lengths O(p(1+1/|η|)). The uniform B₃ interval bound now makes their total count O((p(1+1/|η|))^(1/3)). At H₃ the hypothesis gives ≫p^(2/3). This forces |η|=O(1/p), hence |ub−vd|=O(1). The latter is immediate also when η=0. Since λ is bounded away from zero and u≥1, v is positive for p sufficiently large. The proof only required positive fraction agreement at those three heights.

## Rank of a family of middle-digit readouts

Allow the larger radix range [c₀p,p/3), with small c₀>0 depending only on c. These are still genuine B₃ field charts on the common range x<(c₀p)³. The matrix with rows those sites and columns their middle-digit readouts for every radix has F_p-rank ≳_c p^(1/3). In particular no one labelled universal lifting into a fixed-dimensional affine F_p-space permits linear recovery of all these middle digits.

To prove this, choose a fixed upper endpoint near p/4 and a fixed integer J large enough that the elementary interval upper bound on [0,2^(-J)p/4] is less than half the assumed lower count on [0,p/4]. Of the J successive exact real half-open dyadic intervals immediately below p/4, some [L,2L) contains m≳_c p^(1/3) sites. Rounding the outer endpoints can cost at most two sites. Take those actual integers x₁<⋯<x_m themselves as radices. For x_i and radix x_j the middle digit is floor(x_i/x_j)=1_(i≥j), since all sites lie in [L,2L) and all these radices tend to infinity. The resulting square submatrix is triangular with diagonal ones. Include a constant feature when interpreting this as an affine dimension lower bound.

## Intersections of reordered critical cohorts

There is also a deterministic restriction when the same abstract B₃ chart is read in two affine frames, and the site reordering can be arbitrary. Suppose each physical radix B is comparable to p and every representative used is a genuine digit in [0,B). This holds for the usual representatives when B≥p, and for the smaller-radix self-charts above on their domains. In a physical interval of length H, each digit at place j lies in at most two consecutive intervals of O(1+H/p^j) residues. This follows by dividing by the radix power, then taking the residue modulo that radix. Translations, reflection, and a nonzero field scalar in the coordinate leave its triple-sum cardinality bound unchanged.

For the early cohorts C_F(H), C_G(V) of two frames whose high covectors are independent one has

    |C_F(H)∩C_G(V)| ≪ [p (1+H/p²)(1+V/p²)]^(1/3).

Indeed the two independent linear coordinates of the triple sum have at most O((1+H/p²)(1+V/p²)) possible pairs. Each joint fibre in F_p³ has p points; unordered triples on the intersection are distinct. At H≈p² and V=o(p³), the intersection is therefore o(p^(2/3)). A positive fraction of a critical old p²-cohort cannot remain at subcubic physical height after changing the high direction. Similarly, if the high directions agree but the two covector flags differ on their next step, the old first p-scale cohort lies on a bounded number of affine lines; the new middle or high covector is nonconstant on each of them. A new height V=o(p²) then meets this cohort in o(p^(1/3)) sites by the same triple-sum count.

More generally, for an ordinary B_h chart in F_p^d, take any independent r of the digit covectors from any collection of frames. If the j-th chosen coordinate takes values in a set with h-fold sumset size at most T_j on their common cohort C, then

    binom(|C|+h−1,h) ≤ p^(d−r) ∏ T_j.

Adding affine constants changes no sizes. For an old p^k-scale cohort, its old high covectors cut out just O(1) affine k-planes. Any new high covector at a place j≥k which is nonconstant on those planes gives at new height V the intersection bound O_h,d([p^(k−1)(1+V/p^k)]^(1/h)). Thus retaining a positive fraction of a critical cohort of size ≳p^(k/h) below o(p^(k+1)) forces equality of the two corresponding high-covector spans. Requiring this for every k preserves the entire ordered flag.

The two-window volume exponent is sharp for individual finite B₃ charts. Exchange the two largest places of the physical frame. Use coordinate boxes of side lengths floor(p/4), max(1,floor(t₂/4)), max(1,floor(t₁/4)) with 1≤t₁,t₂≤p. Choose a finite ordinary B₃ subset of [0,N) of size ≳N^(1/3), where N is the product of these three side lengths, and encode it in mixed radix using precisely those widths. Coordinate triples stay below p, so the obtained chart is genuine and has ≳(pt₁t₂)^(1/3) sites. In the two frames every site has height O(t₁p²), O(t₂p²), respectively, using physical radix p. The ordinary finite sets exist by the Bose–Chowla construction at a prime power comparable to N^(1/3), or by its usual integer representative set modulo r³−1. This is a finite box example. It imposes no infinite cubic lower density.

The native audit uses the checked 25-site row in TwentyFive12766Upper.lean. At p=211, all nine radix charts on the common 24-site prefix have 2,600 distinct field triple sums, and none of the 36 ordered smaller-to-larger pairs has an exact affine middle coordinate. At p=65537 the script exhibits an actual five-dimensional triangular submatrix. Run node checks/verify_self_chart_radix_rigidity.js. These checks are finite arithmetic; the uniform statements above are paper proofs. The constraints demand many labelled modular models from a hypothetical counterexample, with no bound yet preventing these models from coexisting.
