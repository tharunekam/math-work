# Cohen–random transfer for the infinite edge-Ramsey problem

Status: complete written supporting proof in ZFC, not a formal Lean forcing proof, not the prize solution. Builds on UniformRandomCylinderNormalForm.md (87fefe3473e2a52f5368716b7822a5c7f067ad4c) and the finite-cylinder approximation therein. It does not change any finite numerical or catalogue files.

## Result

Let I be any infinite ground coordinate set. Write C(I) for the finite partial binary functions on I ordered by extension, and R(I) for the positive fair-coin product probability algebra on I. Interpret "forces" below in the usual Boolean-valued sense. In this note a cover always means a countable triangle-free edge cover.

1. For any ground simple graph A, C(I) forces that A has a cover if and only if R(I) does. Indeed, if a positive condition in either forcing forces a cover, the top of both forcings forces one.
2. If either C(I) or R(I) has a condition forcing existence of a K4-free graph without a cover, the other has a condition forcing the same assertion. No increase of the infinite coordinate cardinal is needed.
3. More generally the transfer holds for the assertion that a K_s-free graph has no countable edge coloring avoiding monochromatic K_r, for fixed finite 3 <= r < s. The proofs below indicate the precise changes.

These are equivalences of forcing routes, not descent to the ground model. In particular, they do not assert that either product actually forces a witness.

## Finite prescription lemma

For a finite partial function t on I with values in a fixed finite alphabet A (here binary or ternary), let "compatible" mean that the union of a finite family is a function. Fix an injective binary block code kappa:A -> 2^d for a fixed finite d>=1. In either product extension there are countably many assignments z_n:I -> 2^d that collectively realize every ground finite prescription (i.e., z_n extends kappa composed with t for some n).

Indeed fix in the ground model an injection b:I x N x {0,...,d-1} -> I, and let z_n(i)(j) be the generic bit at b(i,n,j). For Cohen forcing, for each finite t the set of conditions already arranging a match at some n is dense: choose a column whose finitely many prescribed coordinates avoid the given finite condition and extend it. For random forcing, for each t, matching has probability 2^(-d |dom t|) in any column; these events are independent over n and their union has measure one. For each individual ground t the Boolean value of "some n matches" is one. The Boolean value of the bounded universal statement over the ground set of prescriptions is the meet of these ones, hence one. This is not an assertion about a union of uncountably many null sets in an ordinary pointwise probability space.

## Extract finite incompatible decisions

Let P be either source forcing and p a nonzero condition. A graph name G has a ground vertex set V (a witness on an arbitrary name can be relabeled by an ordinal after strengthening p to decide the cardinal/ordinal). For each e={u,v} let B_e = p meet ||e in G|| in the completion of P. Its possible-edge graph A_p has exactly the edges with B_e nonzero.

We use the following finite certificate fact. Suppose for each e in a ground family of pairs we choose a nonzero Boolean value D_e, and a fixed integer L >= 2, and we wish to detect any L-member subfamily whose Boolean meet is zero. There is a countable partition of these pairs, and a finite prescription t_e for each pair, such that, within each part, if a family of at most L of the D_e has zero meet, its t_e prescriptions cannot be compatible.

For Cohen, choose a finite binary condition t_e below D_e. Compatibility gives a common extension and hence a nonzero meet. One part suffices.

For random, fix epsilon = 1/(4L). For each D_e choose a finite partial binary function f_e with conditional density mu(D_e | [f_e]) > 1-epsilon. Such a cylinder exists by finite-coordinate clopen approximation of a positive measurable set. Put m_e=|dom f_e|. Choose a clopen Q_e = [f_e] intersect A_e, depending on finitely many bits, where A_e uses a finite support F_e disjoint from dom f_e, and
    mu((D_e intersect [f_e]) symmetric_difference Q_e) < epsilon * 2^(-L m_e).
This follows by approximating D_e intersect [f_e] by clopens and intersecting with [f_e], freezing its bits. Set t_e to f_e on dom f_e and to the third symbol * on F_e. Partition the pairs by the integer m_e (additional width/word partitions are optional).

If t_e for h <= L edges of one part are compatible, their binary centers unite to a binary condition g on at most Lm coordinates. Because the star labels are compatible with each other and incompatible with either binary label, every A_e uses coordinates disjoint from dom g. Therefore
    mu(Q_e | [g]) = mu(Q_e | [f_e]).
On [f_e] and [g] the conditional errors between the original event and its approximant are each strictly less than epsilon: their denominators are respectively 2^(-m) and 2^(-|dom g|), both at least 2^(-Lm). Consequently mu(D_e | [g]) > 1-3epsilon. The intersection of the h events has conditional probability > 1-3h epsilon >= 1/4. In particular it is nonzero. This proves the fact. It is the two-scale ternary approximation argument from UniformRandomCylinderNormalForm.md, with general fixed L; it uses no assumption about overlaps of the support sets.

## Cover-transfer lemma for possible graphs

Suppose p in source P forces that G has a cover. Equivalently it forces a triangle-avoiding countable edge colouring c. For each edge e of A_p, choose n_e in N and a nonzero D_e <= B_e forcing c(e)=n_e. This is possible because B_e is the join of its intersections with the Boolean values for all n_e. If e1,e2,e3 form a triangle in A_p with the same n_e, their three D_e have zero meet: a common extension would force all three edges and their common colour, contradicting p.

Apply the finite certificate fact with L=3, giving each edge a countable type a_e and t_e. In either target Q=C(I) or Q=R(I), use the countable sequence z_j from the finite prescription lemma. Assign each edge the colour triple
    (n_e, a_e, least j with z_j realizing t_e).
Every edge receives a colour, forced by the top of Q. A monochromatic triangle would have three matching prescriptions realized by the same z_j and so would contradict the finite certificate fact. The compatibility obstruction is a ground finite combinatorial fact and is absolute. This proves that the top of Q forces a cover of the ground graph A_p. In particular for Q=P this shows that covering a graph name and covering its possible graph below p are equivalent in the following precise sense: p forces the name coverable iff the top of P forces A_p coverable. The reverse implication restricts the cover of A_p to the name below p. For a fixed ground graph A all edges are possible below every nonzero p, proving result 1.

For K_r instead of triangles use L=binomial(r,2) and the same argument.

## Transfer of witness existence

Suppose p in P forces that G is K4-free and has no cover. The six B_e around each four-clique of A_p have zero meet. Apply the finite certificate fact with L=6, D_e=B_e. For each countable type a define the ground class graph A_a with just the possible edges of that type. For either target forcing Q, let H_a be the graph name on V keeping an edge of A_a exactly when one generic assignment z:I -> 2^d matches its t_e. This uses a coordinate bijection I x {0,...,d-1} with I (infinite cardinality); for each individual t_e matching is a nonzero cylinder. Every H_a is forced K4-free because every four-clique of A_a has incompatible prescriptions. The possible graph for H_a below the top is exactly A_a.

Suppose, toward a contradiction, that no condition of Q forces existence of a K4-free graph without a cover. Then its top forces every H_a to have a cover (forcing classical negation of the existence assertion). By the cover-transfer lemma with source Q and target P, the top of P forces each ground graph A_a to have a cover. Since the family is countable, its union A_p is forced coverable: take the union of the countable covers (or use first covering indices). Restrict to G below p, contrary to its forced Ramsey property. Hence some nonzero Q-condition forces a K4-free graph without a cover. In fact some particular H_a already has the required Ramsey property below a nonzero condition. Such a graph is automatically infinite.

The proof is symmetric in P and Q. For fixed finite r<s apply the same proof with L=binomial(s,2) in the witness extraction and L=binomial(r,2) in the cover-transfer lemma.

## Consequences and remaining gap

* There is no need to find a genuinely different random-forcing construction if a Cohen product construction of the same coordinate cardinal can be found; conversely random forcing provides an equivalent route even if the original construction is Cohen.
* A given ground graph's susceptibility to a countable avoiding edge coloring after these two products is identical, including at the cardinal threshold for the product. This holds for arbitrary ground graphs, not just K4-free ones.
* A prospective first-witness construction may be taken to use only a finite partial prescription per possible edge in either product. The coordinate universe is unchanged in cardinality. No assumption of countable vertex supports is required for this transfer.
* This does NOT supply a ground witness or prove that Cohen or random can introduce one. When the coordinate set has ground size at most the continuum, earlier sigma-linked reflection already gives ground descent. For larger coordinate sets the conflict/selector and vertex-support gaps remain. The positive relative consistency result in Shelah Sh289 uses another forcing and is not implied to transfer by this argument.
* This is a mathematical note awaiting independent review. No pinned Lean forcing formalization was run; the exact upstream root remains open. Do not file this as a root or infer catalog credit.

Next: determine whether an actual finite-prescription witness can be forced by either product (or find further ZFC descent), separately from the ongoing finite 29-edge kernel campaign.
