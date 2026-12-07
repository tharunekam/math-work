# Exact threshold for maximal lower-order extensions, including repeated added sites

For integers 2≤r≤h, there exists an infinite B_h set globally maximal as a B_r set **if and only if h<2r**. In this range every finite B_h seed has such an extension and can even be made a complete signed basis rA−(r−1)A=ℤ, as shown in CompleteSignedBasisThreshold.md. For h≥2r there is a uniform finite converse applying to the entire infinite old row and to every finite B_r extension of it.

Let A⊂ℕ be B_(2r), let F be a finite set of additional integers, and suppose A∪F is B_r. Whenever the prefix [0,R] contains n sufficiently many A-sites, there are ≫_r n^(2r) distinct new integers x in [0,(r+1)R] individually addable to A∪F while preserving B_r. For fixed F the fraction of the specific candidate family excluded tends to zero. The assertion also applies to a finite A. In particular every maximal B_r completion of an infinite B_(2r) row adds infinitely many outside sites.

## Candidate grid with distinct integer outputs

Fix the least site a₀ of the prefix. From the remaining sorted sites choose 2r disjoint pools of size m=floor((n−1)/(2r)), with the last r+1 pools all above the first r−1 pools. For a tuple with one entry from each pool define

    x = u₁+⋯+u_(r+1) − v₁−⋯−v_(r−1) − a₀.

All candidates are positive and ≤(r+1)R. They are distinct: x+a₀ is a primitive (r+1)-minus-(r−1) label, of total order 2r. Two such labels force equal signed multiplicity vectors by B_(2r), and disjoint pools identify the ordered choices. There are m^(2r) candidates.

If a new x is obstructed in A∪F, cancel copies of x shared by both sides of a violating r-sum equality and orient the remaining copies positively. This gives kx=sum(P)−sum(N) for 1≤k≤r, with P,N multisets from the old row of lengths r and r−k after common old padding. A candidate which was itself old also has such an identity with k=1. Choose any one certificate per excluded candidate. Color by k and the two complete multisets of entries used from F∖A (including their side). All remaining entries in the certificate belong to A, and give a finitely supported integral multiplicity vector C(x). Its positive mass is at most r and its negative mass at most r−k. There are at most r(1+|F|)^(2r) times a constant depending only on r distinct colors, independently of R and of the sizes or locations of the actual obstruction vertices. For F empty the k=1 alternatives are directly impossible by the primitive (r+1)-minus-r expression defining x.

## Adjacent choices and a monochromatic box

Two candidates of the same color differing in one coordinate differ in value by b−a, or by a−b for a negative pool. Their fixed F contributions cancel. Cross-add the old certificate multisets and k copies of a or b. Both sides now have the same length and at most r+(r−k)+k=2r entries of A. Pad to 2r if necessary. B_(2r) identifies these formal multisets, giving the coordinate identity

    C(x')−C(x) = ±k(e_b−e_a)

in the free integral group on all A-sites. It is essential here that the B_(2r) hypothesis is imposed on A, while the potentially remote F-witnesses have already been fixed by the color.

For fixed k put d=floor(2r/k). In a monochromatic two-choice box on d variable coordinates (all other coordinates fixed), sum the adjacent identities along a path between opposite corners. All changed sites are distinct since the pools are disjoint. The resulting difference of the two vectors has positive mass exactly kd. On the other hand it has positive mass at most r+(r−k)=2r−k from its two endpoint certificates. Since kd>2r−k, this is impossible. This works for k=1 as well by using all 2r coordinates. When F is empty, only k≥2 remains and at most r varying coordinates are needed.

For clarity, in a subset of density δ in an m×⋯×m product of d finite sets, the probability that all 2^d vertices of a random two-choice box lie in the subset is at least δ^(2^d), sampling the two coordinates independently with replacement. One proof is successive Cauchy–Schwarz (or induction). To detail the induction, choose the last two coordinates y,z independently, intersect their sections, then apply the (d−1)-dimensional estimate conditionally. Jensen bounds the result by the 2^(d−1)th power of the average section-intersection density, which is at least δ² by the one-coordinate Cauchy–Schwarz inequality. If no nondegenerate full box is present, the probability is at most d/m by the union bound for a repeated coordinate. Each fixed-color fibre therefore has density ≤(d/m)^(1/2^d). Averaging over the fixed other coordinates preserves the same bound. Summing the finite colors, the excluded fraction is O_r((1+|F|)^(2r) m^(−1/2^(2r))). For F empty it is O_r(m^(−1/2^r)). This proves the claimed count and also handles obstructions using several copies of x, including unbounded old vertices on both sides.

As a finite strengthening choose δ_r=1/(4r·2^(2r)). If |F|≤m^δ_r the excluded proportion is O_r(m^(−1/(2·2^(2r)))). Thus for all large m one may greedily append at least floor(m^δ_r) genuinely fresh sites from this same bounded grid to A while preserving B_r. Starting with any prescribed fixed compatible finite F gives the same assertion for at least a constant multiple of m^δ_r additional sites.

The obstruction for maximal Sidon sets is the r=2 case. The generic argument works at every order, without a density assumption, a doubling subsequence, or bounds on the other endpoints in a failed insertion.

## A sharper obstruction bound via coordinate paths

A monochromatic path changing each of d=floor(2r/k) different coordinates exactly once already forces opposite-endpoint positive mass kd>2r−k. In an m-sided d-dimensional grid, every subset of more than d m^(d−1) vertices contains such an ordered path. Starting with the allowed endpoints, work backwards through directions d,…,1. Remove all singleton fibres in the current direction. This loses at most m^(d−1) points per round. From any final survivor is a different next choice in that direction within the preceding layer; continuing reaches the original set. Distinct directions use disjoint pools. Hence the color density in each slice is at most d/m, and the total excluded proportion improves to O_r((1+|F|)^(2r)/m). The combinatorial exponent one itself is sharp: tuples having exactly one coordinate equal to its distinguished value form d(m−1)^(d−1) vertices, and no allowed single-coordinate move changes which coordinate is distinguished. Each component is fixed in a necessary direction.

One may therefore greedily add c_r m^(1/(2r)) distinct sites from the same sparse structured grid while preserving B_r, since the color bound leaves at least half its candidates available at every such step for small enough c_r. The separate ambient Banach-density-one insertion theorem and the growth bounds for increasing greedy completions appear in AmbientLowerOrderInsertions.md.
