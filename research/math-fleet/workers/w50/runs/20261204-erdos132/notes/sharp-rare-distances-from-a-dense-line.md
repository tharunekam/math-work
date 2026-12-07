# Sharp rare-distance bounds from a dense line

Let A be n distinct points in the Euclidean plane. A positive distance is rare if it occurs on at most n unordered pairs; R counts the rare values. Let an affine line contain h points of A. The following estimates concern the number of rare distances of the entire configuration.

1. When h≫n^(10/11) in the sense h/n^(10/11)→∞, at least h−o(h) distances are rare.
2. If h≥δn for fixed δ>0 and A is noncollinear, then R≥floor(3h/2)−exp(Cδ log h/loglog h) for h sufficiently large. This rate of loss, up to the constant in the exponent, is attained by a line of equally spaced integer points and one point above their midpoint.
3. If all of A is collinear, every positive distance is rare and there are at least h−1 distinct values. For fixed positive line density, statements 2 and 3 imply the sharp universal leading coefficient one.

The earlier stock theorem in lines/LinearBound.lean gives h+1−2(n−h) for a collinear subset and at least one outside site. It supplies meaningful finite bounds complementary to the asymptotic statements here.

## Count the occupied horizontal lines

Make the core horizontal by a rigid motion and take its y-coordinate to be zero. Write B for the h core x-coordinates. Let D be the number of all realized positive distances. Since each of the D−R frequent lengths uses at least n+1 pairs, D≤R+n/2. In proving statement 1 we may assume R<h, hence D≤3n/2. In proving statement 2 we may assume R<3h/2, hence D≤2n. Use D≤2n throughout. Between any two occupied horizontal lines, including a line paired with itself, each realized distance specifies at most two signed horizontal differences. Zero also has to be allowed on a line paired with itself. Thus every pair of individual projected sets U,V has |U−V|≤2D+1.

Here is the incidence estimate used below. Suppose f is strictly convex on ℝ, or strictly concave, and E,C,V are finite nonempty real sets. Write P=|E+C| and Q=|f(E)+V|. Consider the |C||V| translates of the graph of f, each carrying |E| points of the grid (E+C)×(f(E)+V). Distinct translates meet at most once because the difference of translates in their horizontal parameter is strictly monotone. The point–pseudoline incidence bound gives

    |E| ≪ (PQ)^(2/3)/(|C||V|)^(1/3) + PQ/(|C||V|) + 1.

All constants below are absolute unless indexed by δ. The graph argument is the one used in the convex sumset inequality of Elekes–Nathanson–Ruzsa. We use the displayed unequal-size form, retaining the linear incidence terms. [G. Elekes, M. B. Nathanson and I. Z. Ruzsa, *Convexity and sumsets*](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1999-95.pdf)

Select one off-line site at each of t distinct positive absolute heights. The t spoke palettes to B each have at least ceil(h/2) lengths by intersection of two circles or by the quadratic formula along B. Two different absolute heights satisfy a comparison x²−y²=c≠0 in horizontal displacements from the corresponding sites. Exchange variables so c>0 and split x=±sqrt(y²+c). For each sign the function is strictly convex or concave everywhere. The input and output sets lie in translates of B. Using −B for both translation sets makes both grid widths at most |B−B|≤2D+1. Thus the intersection of every two spoke palettes has size at most a constant times

    L = n^(4/3)/h^(2/3) + n²/h² + 1.

If h/n^(7/8)→∞, then t=ceil(8n/h) of these palettes would contain at least th/2−O(t²L)>2n values for all sufficiently large n. This contradicts D≤2n. Consequently the total number M of occupied horizontal lines is O(n/h), counting zero and allowing both signs of each absolute height. In particular M=Oδ(1) at fixed density. All estimates below apply separately along any sequence satisfying the stated asymptotic hypotheses.

## Bound the frequent core lengths by their ranks

Order the core coordinates b₀<b₁<...<b_{h−1}. Let T={d_j=b_j−b₀: 1≤j≤h−1}. A horizontal edge in B at d_j must have right endpoint at least b_j; that right endpoint determines the edge. Thus at most h−j horizontal edges on B have length d_j. Across the other horizontal layers there are at most n−h edges at this fixed length, again by orienting to the right. A frequent d_j therefore needs at least j+1 nonhorizontal edges of A at d_j. If F of these h−1 lengths are frequent and H is the number of nonhorizontal edges at values in T, then F(F+1)/2≤H.

Fix one point in a layer of u points and examine edges from that pin into a different layer with v points and nonzero height gap c. The length at signed horizontal offset x is sqrt(x²+c²), a strictly convex function of x. Restrict to those lengths in T. In the incidence estimate the input translation set can be the negative of all v target coordinates, giving width at most v-layer's difference set. The output translation set is −B, giving width at most |B−B|, since T⊆B−b₀. Both widths are at most 2D+1. This bounds the number of matching endpoints at the pin by O(n^(4/3)/(hv)^(1/3)+n²/(hv)+1). The variable x is a signed displacement and uniquely specifies its endpoint.

Repeat from the other side of this pair of layers and take the smallest of the two edge bounds. Equivalently take the pins on the smaller side. For each pair sizes u,v the resulting bound is

    O(n^(4/3)h^(−1/3)(uv)^(1/3) + n²/h + sqrt(uv)).

Indeed when u≤v, u/v^(1/3)≤(uv)^(1/3), u/v≤1, and u≤sqrt(uv). Summing over layer pairs, use Σu=n, Σu^(1/3)≤M^(2/3)n^(1/3), and Σsqrt(u)≤sqrt(Mn). With M=O(n/h),

    H ≪ n^(10/3)/h^(5/3) + n⁴/h³ + n²/h.
    F ≪ n^(5/3)/h^(5/6) + n²/h^(3/2) + n/h^(1/2).

The final right side is o(h) if h/n^(10/11)→∞. Since R≥h−1−F, this establishes statement 1.

## Isolate a second family with bounded multiplicity

Assume A is noncollinear and h≥δn. Let U be the union of all horizontal coordinate sets of A, including B. We have h≤|U|≤n and |U−U|≤M²(2D+1)=Oδ(h). Plünnecke's inequality now gives |U+U|≤Oδ(|U|). The Green–Ruzsa theorem puts U in a proper generalized arithmetic progression P in ℝ of rank bounded in δ and size Oδ(h). The finite subgroup in the coset-progression conclusion is trivial in ℝ. In a proper representation each side length is Oδ(h). [G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*](https://arxiv.org/abs/1101.3507) · [B. Green and I. Z. Ruzsa, *Freiman’s theorem in an arbitrary abelian group*](https://arxiv.org/abs/math/0505198)

There are at most M² absolute vertical gaps between occupied lines. For each such gap c≥0 let S_c be the set of positive Euclidean lengths realized by an edge of height difference c. A length common to S_c and S_e for c≠e has two signed horizontal offsets x,y∈U−U satisfying (x−y)(x+y)=e²−c²≠0. Both factors lie in 2P−2P, which has a bounded-rank progression representation with all side lengths Oδ(h), since constants cancel and each coefficient varies over an integer interval at most four times as long. An ordered pair of factors uniquely recovers x,y and hence the common length. Chang's factorization bound gives

    |S_c ∩ S_e| ≤ exp(Cδ log h/loglog h).

This bound is uniform in c,e, the progression generators, and the nonzero represented number. Chang's Remark 1 explicitly permits real generators and improper enlarged progressions. Summing over the bounded number of gap pairs, a set of at most exp(C′δ log h/loglog h) lengths accounts for every possible overlap. Outside it, a length belongs to exactly one vertical gap. [M.-C. Chang, *Factorization in generalized arithmetic progressions and applications to the Erdős–Szemerédi sum-product problems*, Proposition 3 and Remark 1](https://math.ucr.edu/~mcc/paper/110%20Factor.pdf)

The horizontal gap already gives at least h−1 lengths; at that gap each vertex has at most two neighbors at a given length. We now exhibit a positive gap c giving at least ceil(h/2) lengths and at most n edges at each individual length *at that gap*. Write a<b for the extreme occupied heights and z for the height of the h-point line.

- If z is not the midpoint, choose its gap to the farther extreme. This exceeds (b−a)/2, so no occupied level can have neighbors both c above and c below. Such level pairs form a matching. At a fixed Euclidean length a site has at most two neighbors on its single target level. Pinning a site on the extreme level gives at least ceil(h/2) distances to the core.
- If z=(a+b)/2, try c=(b−a)/2. The only chain of three levels at this gap is a,z,b, since its extreme separation would be the entire span. All remaining level components are isolated pairs or singletons. If the total number w of sites on the extreme lines is at most h, then the two adjacent layer pairs in this chain have at most 2w≤w+h edges at any given length by orienting from the extremes. Every isolated pair has at most the number of its sites in edges. Thus the whole gap has at most n edges per length and, as above, at least ceil(h/2) lengths.
- If z is the midpoint and w>h, choose c=b−a instead. Only the two extreme levels realize this gap. Their x-coordinate difference set has at least w−1 elements. Indeed a monotone walk increasing one term or decreasing the other produces |U_a|+|U_b|−1 strictly increasing differences. Each Euclidean length identifies at most two differences, so at least ceil((w−1)/2)≥ceil(h/2) lengths occur. Degree at most two gives the required edge bound.

The horizontal palette and the selected positive-gap palette together supply at least h−1+ceil(h/2) lengths before discarding overlaps, counted with palette multiplicity. Removing every contaminated length costs at most twice the overlap bound, which is absorbed in its constant. Each remaining label occurs only in its chosen gap, has positive count, and has at most n occurrences in A. This proves the bound in statement 2.

## A sharp family

Let C be a product of the first j odd primes, j≥1, and put M=C. Take the h=2M+1 integer sites (−M,0),...,(M,0), together with the one site (0,sqrt(C)). All positive lengths in this set are rare. An integer d in [1,2M] has h−d horizontal edges and at most two new spokes, giving at most h+1=n. Every other distance has at most two spokes.

The h−1 horizontal lengths are the integers 1,...,2M. The M+1 distinct spoke lengths are sqrt(x²+C), 0≤x≤M. A common value d corresponds bijectively to an unordered positive factorization C=ab, a≤b. Namely a=d−x, b=d+x are odd, and inversely d=(a+b)/2, x=(b−a)/2 satisfy the required cutoffs since b≤C=M. The positive squarefree nonsquare C has exactly 2^(j−1) such factorizations. Hence

    R = 3M+1−2^(j−1) = floor(3h/2)−2^(j−1).

The prime number theorem gives log h=(1+o(1))j log j. The unavoidable loss along this family is exp((log 2+o(1))log h/loglog h). Even with one off-line site, the estimate cannot have bounded loss or a loss of size exp(o(log h/loglog h)). Arbitrary real coordinates are permitted both in this construction and in the upper estimate.

The general theorems in this note are mathematical deductions using the cited published results. The independent executable examples in the companion receipt use exact integers and check individual squared-distance multiplicities. Their finite verification establishes those examples.
