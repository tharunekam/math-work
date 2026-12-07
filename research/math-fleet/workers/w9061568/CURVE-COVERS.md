# Four-point lines and a growing number of low-degree curves

Suppose S consists of n real planar points, no five collinear. Suppose k≥1 plane curves, each of degree at most a fixed d, cover all but m of them. Write t₄(S) for the number of lines containing exactly four points of S. Then

    t₄(S) ≤ C_d (k^(7/6) n^(11/6) + kn) + m(n−1)/3.

In particular, k=o(n^(1/7)) and m=o(n) imply t₄(S)=o(n²). Conversely, for fixed ε>0 and d, if t₄(S)≥εn² along a sequence and m=o(n), these covers require k=Ω_{d,ε}(n^(1/7)). These are restricted consequences of a published incidence theorem. The registered target has no covering hypothesis.

## Deduction

One point of S lies on at most (n−1)/3 four-point lines, since their other triples are disjoint. Discard the m outliers. Factor the defining polynomials over the complex numbers and discard covered points lying on linear components. There are at most dk such components and each contains at most four points of S. A complex line containing two distinct real points is the complexification of their real line. The four-point lines lost by the second deletion number at most 4dk(n−1)/3.

For the remaining points, assign each to a single nonlinear irreducible component containing it, combining identical components. Work over the complex numbers throughout the incidence estimate; the real points lie in that field. Take k≤n, as pair counting suffices if k>n. Divide each assigned class into blocks of size at most s=⌈n/k⌉. The sum of the rounded-up class sizes divided by s is at most n/s+dk, so the number of nonempty blocks is at most (d+1)k.

Every surviving four-point line supplies a triple of distinct points for which the union of its assigned components has degree at least four. If all four points have the same label, their component has degree at least four by Bézout, since it is irreducible and nonlinear. If there is more than one label, take two differently labeled points and any third point. The two distinct nonlinear irreducible components already have total degree at least four. Choose one such ordered triple for each line. Distinct lines give distinct triples.

For each ordered triple of blocks whose parent components have union of degree at least four, Raz, Sharir and de Zeeuw, Theorem 6.1, bounds the number of proper collinear triples by O_d(s^(11/6)). It applies to repeated component labels and counts triples of distinct points. For unequal block sizes one may enlarge the individual finite sets to s points of their respective complex curves. This leaves the exception (their union is a line or cubic) excluded. Summing over at most ((d+1)k)^3 ordered block triples and using s≤2n/k gives the first term. Distinct lines have disjoint sets of determining triples, so this counts all retained lines. Restoring the deleted points proves the displayed bound.

## Literature

- Orit E. Raz, Micha Sharir and Frank de Zeeuw, *Polynomials vanishing on Cartesian products: The Elekes–Szabó Theorem revisited*, Theorem 6.1 and Corollary 6.3. https://arxiv.org/abs/1504.05012
- György Elekes and Endre Szabó, *On Triple Lines and Cubic Curves*, Theorem 4.3, prove the bounded-degree instance of the four-in-a-line problem. https://doi.org/10.1007/s00454-023-00556-3
