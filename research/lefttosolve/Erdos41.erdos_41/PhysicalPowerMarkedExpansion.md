# Polynomially many marks on physical rainbow sums

Fix \(h\ge2\), \(2\le k\le d\), and \(D>0\). Suppose \(A=\{a_1<\cdots<a_n\}\subseteq\mathbb N\) is ordinary \(B_h\), with \(a_i\le Di^h\). Set \(T=n^h\) and \(P(x)=\sum_{j=k}^d\lambda_jx^j\), where \(\sum \lambda_j^2=1\). Form the rainbow \((h+1)\)-words by taking one site from each fixed rank residue modulo \(h+1\). For all sufficiently large \(n\),
\[
 \#\left\{\left(\sum_{a\in w}a,\ \sum_{a\in w}P(a/T)\right): w\ \text{rainbow}\right\}
 \ \gg_{D,h,d}\ n^{\,h+1-h/(2k)} .
\]
Every resulting word has \(h+1\) distinct sites. Adding any affine function to \(P\) has no effect on the support cardinality, since the number of sites and their physical sum are already known. There is also the direct \(\gg n^h\) bound from keeping one role fixed and using \(B_h\) on the others.

At order three this gives \(\gg n^{13/4}\) for every normalized quadratic-and-higher direction, with no exceptional direction, and \(\gg n^{\,4-3/(2e)}\) for a physical monomial of any fixed degree \(e\ge2\). A pure cubic thus gives \(\gg n^{7/2}\). The separate \(n^{7/2-o(1)}\) all-but-one-direction bound for joint quadratic/cubic directions in FourSumMomentProjections.md applies on a single polynomial-diameter block. The present bound \(n^{13/4}\) also covers its potentially exceptional direction, with the additional prefix cap. We do not prove \(7/2\) for every quadratic/cubic direction.

## Close pairs and separated high drivers

Write \(G(H)\) for the number of positive physical gaps of this row of size at most an integer \(H\ge1\). Each is represented by a unique ordered pair, by \(B_2\) (pad with a fixed site to order \(h\)). Put \(m=|A\cap[0,H]|\). If \(m\ge2\), then for \(h\ge3\)
\[
 G(H)\binom{m+h-4}{h-2}\le(h-1)^2 H .
\]
Indeed to each \(b-c\in[1,H]\) append an unordered multiset of \(h-2\) anchors in the early window, none equal to \(c\). There are at least the displayed binomial number of choices. The signed value lies in \([1,(h-1)H]\). At a fixed signed value the \(h-1\) positive entries and the one negative entry are determined as multisets by \(B_h\): compare two records, move the negative entries across, and use that the negative entry is absent from its own positive support. There are at most \(h-1\) choices of which positive entry was \(b\). At \(h=2\) simply use \(G(H)\le H\). This is the early-anchor padding estimate specialized to the full positive native-gap set.

Take \(H=\lfloor n^{h/2}\rfloor\). The cap gives \(m\gg_D n^{1/2}\), hence \(G(H)\ll_{h,D}n\). Among any \(c n\) high sites there is therefore a set of \(\gg_{h,D,c}n\) sites pairwise separated by more than \(H\). For example the graph joining sites at distance at most \(H\) has \(O_{h,D}(n)\) edges by unique native gaps; the random-ordering independent-set bound \(\sum_v(1+\deg v)^{-1}\) and Cauchy give the assertion.

Choose the role zero sites among the final half of the ranks. Their normalized values \(a/T\) lie in \([c_h,D]\) for large \(n\), by the ordinary \(h\)-sum interval count. There is a fixed \(\eta>0\) and a subinterval containing at least \(c n\) of those roles where the derivative of the current \(P\) has fixed sign and magnitude \(\ge\eta\). The constants are uniform over the polynomial coefficients. Indeed their unit sphere is compact; the normalized high-driver measures have positive mass and the Frostman estimate \(C_h(n^{-1}+|I|^{1/h})\) on intervals from triple or \(h\)-sum packing. In a limiting sequence the limiting polynomial has nonzero derivative with only finitely many roots. A positive-mass subinterval away from these roots has a uniformly nonzero derivative with fixed sign on a neighborhood, also for all sufficiently late polynomials. This proves the uniform assertion by contradiction.

Use the separated subset just obtained inside this subinterval. The real marks \(P(a/T)\) of any two selected high drivers differ by at least \(\eta H/T\).

## Small physical donors have narrower marks

Set \(\ell=c_0 n^{-h/(2k)}\) with \(c_0>0\) small in terms of \(\eta,h,d\). Take the other \(h\) rank roles in the prefix with \(a_i\le\ell T\); there are \(\gg_{h,D,c_0}n^{1-1/(2k)}\) available in each from the cap at those earlier ranks. They lie outside the final-half driver roles and are physically disjoint from the drivers for large \(n\). For \(0\le x\le\ell\le1\), \(|P(x)|\le d\ell^k\). Thus the entire mark range of their rainbow \(h\)-words has diameter at most \(2hd\ell^k<\eta H/T\). Translating these words by two different selected high-driver marks gives disjoint mark ranges.

For each fixed driver, all the \(h\)-word physical labels are distinct by \(B_h\), even when some of their marks coincide. Each selected driver therefore contributes a disjoint family of \(\gg n^{h-h/(2k)}\) outputs \((\text{physical sum},\text{mark sum})\). The \(\gg n\) drivers prove the asserted exponent. The proof only uses the upper terminal height, the early supply of at least order \(\sqrt n\) anchors at scale \(H\), and the supply of order \(n^{1-1/(2k)}\) sites in the donor roles by scale \(\ell T\). For an infinite putative cubic counterexample all three conditions hold at every sufficiently large terminal.

The same count lower-bounds the additional marked information among true equal physical words. At \(h=3\), the number of physical rainbow four-sum fibers is \(O_D(n^3)\); thus some such fiber has \(\gg n^{1-3/(2k)}\) distinct marks. The covariance theorem in RainbowPowerCovariance.md instead controls a positive fraction of all comparisons and their normalized separation, with a fixed finite list of power directions.

The adjacent native replay exhausts all physical mixed \(2+2\) marks at powers 2–4 on the three concrete deadline witnesses, and checks the integer old-anchor bound at every width up to the last site. At ranks 16, 19 and 20, the respective 1296, 2475 and 3025 mixed words all have distinct joint labels at each tested power. This sample verifies counting conventions, independently of the asymptotic proof.
