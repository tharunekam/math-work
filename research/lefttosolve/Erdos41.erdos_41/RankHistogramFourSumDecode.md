# Rank information in equal four-sums

Let \(A\) have \(n\) sites and the ordinary \(B_h\) property with repeated summands allowed. Take \(h+1\) pairwise disjoint role classes of size at least \(\alpha n\) each. A word chooses one site of each class. Its outputs are its exact integer sum \(S\) and the unordered histogram \(P\) of its site tags. The tag of each site is fixed in advance and has at most \(m\) sites in its preimage. Set \(a=\lfloor(h+2)/2\rfloor\) and \(k=n/m\). Constants below may depend on \(h,\alpha\).

## Every assignment of tags

The number of ordered pairs of different words with the same \((S,P)\) is
\[
 O_h(n^{h+2-a}m^a).
\]
Two different words with the same sum share no site. A shared site cancels, after which \(B_h\) and the disjoint roles recover the words. Fix any \(h+2\) of the \(2h+2\) slots in a genuine comparison. The remaining \(h\) slots have a prescribed signed sum. If two completions existed, move their negative slots across the equation. Each side has exactly \(h\) terms. Uniqueness gives equality of the two signed counting measures. Within each completion the plus and minus supports are disjoint, so their positive and negative multisets agree separately. Their roles determine the slot order. To count the comparisons with matching tags, choose one of the at most \((h+1)!\) ways to match the positive and negative slots by equal tags. Prescribe both endpoints of \(a\) matched pairs in at most \((nm)^a\) ways, then one more arbitrary site if \(h+2\) is odd. These slots suffice by the preceding argument.

There are \(W\asymp_\alpha n^{h+1}\) words. If the diameter is at most \(Dn^h\), the entropy of the histogram conditional on the true sum for a uniform word obeys
\[
 H(P\mid S)\ge \log\min(n,k^a)-O_{h,\alpha,D}(1).
\]
Indeed the sum of squared \((S,P)\) probabilities is at most \((W+O_h(n^{h+2}k^{-a}))/W^2\). Jensen bounds Shannon entropy below by the negative log of this quantity. There are at most \(1+(h+1)Dn^h\) possible sums. Without any diameter restriction the joint output identifies its word for all but \(O_{h,\alpha}(n/k^a)\) of the words in relative terms. For \(h=3\), every partition with \(k/\sqrt n\longrightarrow\infty\) decodes almost every word.

For random independent uniform tags in \(k\) classes the expected count of genuine joint collisions is \(O_h(n^{h+2}/k^{h+1})\). The \(2h+2\) sites of a true comparison are all distinct. Each of the fixed possible tag matchings has probability \(k^{-(h+1)}\). The same bound up to a constant depending on \(h\) holds for a uniformly random partition with class sizes \(\lfloor n/k\rfloor\) or \(\lceil n/k\rceil\), \(1\le k\le n\). Reveal the first word's classes before assigning the second word's sites. Thus a balanced partition can decode almost every word for \(k/n^{1/(h+1)}\longrightarrow\infty\). For cubic-priced rows the output counting obstruction makes this exponent best possible as a threshold power.

The slot argument alone cannot improve the exponent \(a\). Over an odd field of size exceeding \(2h+2\), choose nonzero \(s_1,\ldots,s_{h+1}\) with distinct squares. Evaluate a uniform polynomial of degree at most \(h+1\) at the \(2h+2\) points \(\pm s_j\). Any \(h+2\) slots are independent uniform values and uniquely determine the entire array. All the matched opposite-coordinate values agree precisely when the odd part of the polynomial vanishes. The odd part divided by the variable is a polynomial in its square of degree at most \(a-1\), so agreement has probability exactly \(q^{-a}\). This is an obstruction to inference from the slot condition alone. The model does not assert equality of two physical sums in the integers.

## Rank-local collisions in every true cubic row

Suppose \(A\) is \(B_3\) with diameter at most \(Dn^3\); enlarge \(D\) to at least one. Form consecutive complete rank bins of size \(4b\) and omit the remainder. Assume \(8b\le n\). There are \(r=\lfloor n/(4b)\rfloor\ge n/(8b)\) complete bins. At least half have physical span at most \(2Dn^3/r\le16Dn^2b\), since their spans telescope. In each such bin split ranks into quarters \(L_1,L_2,U_1,U_2\) in that order. In both types \(i=1,2\) use every positive gap from one \(L_i\) site to one \(U_i\) site of the same bin. Each type has at least \(nb/16\) different native gaps by \(B_2\). The sites of the four different roles are disjoint across all bins.

Consider the \(L\ge n^2b^2/256\) records consisting of one edge of each type, labelled by the sum of their two positive gaps. At most \(M=33Dn^2b\) different integers occur. In every fixed label fiber the distinct records are entirely site-disjoint. One shared site cancels from the equality of four-sums
\[
 u_1+u_2+l'_1+l'_2=u'_1+u'_2+l_1+l_2.
\]
Triple uniqueness and the four disjoint roles force the two records to coincide. At least half the records belong to fibers of size at least \(L/(2M)\ge b/(16896D)\). For \(b\ge33792D\), the number of ordered pairs of distinct records with equal label is at least
\[
 L^2/M-L\ \ge\ n^2 b^3/(4325376D).
\]
Each comparison is a true eight-distinct-site equality of rainbow four-sums. The four opposing pairs of ranks each belong to a single rank bin, including when the two records use different bins. The ordered four-sums with their role assignment recover the signed records. This proves a simultaneous lower bound of order \(n^2m^3\) at every rank-bin width \(m=4b\) in the indicated range. It holds on every translated cubic-diameter interval of sites. The tags in this lower bound are the ordinary contiguous rank bins; the four role classes were selected in their quarters.

For two distinct source shells with \(N_i\) sites and diameter at most \(D N_i^3\), the same argument gives \(\gg N_i b_i\) directed gaps inside rank bins of width \(O(b_i)\) in each shell. Label a record by the sum of a gap from each shell, with disjoint endpoint roles. At least half its records are in pairwise site-disjoint fibers of size
\[
 \gg \frac{N_1b_1\,N_2b_2}{D(N_1^2b_1+N_2^2b_2)}.
\]
This gives exact mixed-shell coincidences even if the native gap scales differ. It asserts one label per fiber and does not identify a common label through arbitrarily many prescribed shells.

## A cubic-diameter field chart attains the rank-local order at every resolution

For any prime \(p>3\), put \(B=4(p-1)+1\) and take the \(p\) integer sites
\[
 a_t=B^2t+B[t^2]_p+[t^3]_p,\qquad 0\le t<p .
\]
The sites are in parameter order and have diameter less than \(16p^3\). Equality of up to four integer summands gives equality of the first three power sums modulo \(p\) by carry-free readout. Newton's identities give \(B_3\). In any two different true equal four-sums every site on one side differs from every site on the other side.

Fix a matching of their four positions, with nonzero parameter differences \(d_i\in\mathbb F_p\). If \(\sum d_i\ne0\) there is no comparison. Otherwise write the paired parameters as \(c_i+d_i/2,c_i-d_i/2\). The other moment equalities become
\[
 \sum_i d_i c_i=0,\qquad 3\sum_i d_i c_i^2=-\tfrac14\sum_i d_i^3.
\]
The diagonal form \(\sum d_i c_i^2\) is nonsingular on the ambient four-space. The indicated hyperplane is the orthogonal complement of the isotropic vector \(\mathbf1\), with radical exactly its span. Quotienting by this span gives a nonsingular binary quadratic form. Its determinant has square class \(-\prod d_i\) since the isotropic vector splits off a hyperbolic plane of determinant minus a square. For \(\chi\) the quadratic character and \(e=\chi(\prod d_i)\), the exact number of full modular comparisons on these prescribed offsets is
\[
 \begin{cases}
 p\bigl(p+(p-1)e\bigr),&\sum_i d_i^3=0,\\
 p(p-e),&\sum_i d_i^3\ne0 .
 \end{cases}
\]
Indeed a split binary form is equivalent up to scalar to \(xy\), with \(2p-1\) or \(p-1\) solutions at zero or nonzero levels. A nonsplit form is a scaled quadratic norm, with \(1\) or \(p+1\) solutions respectively. The radical contributes the final factor \(p\).

In particular any fixed four nonzero offsets support at most \(2p^2\) ordered comparisons, counting also permutations giving the same unordered physical word. A prescribed offset palette \(J\subseteq\mathbb F_p\) has at most \(|J|^3\) applicable ordered quadruples. If every matched rank pair is within \(m\) ranks, take \(J=[-m,m]\setminus\{0\}\) modulo \(p\), with zero discarded. Summing over the bounded number of position matchings gives \(O(p^2m^3)\) true nontrivial physical comparisons. Combined with the preceding lower bound, the order \(n^2m^3\) is attained simultaneously at all \(C\le m=4b\le n/2\) on single ordinary cubic-diameter donors. This rules out strengthening the lower order in that regime for all finite rows. It leaves comparisons between growing numbers of compatible critical shells open.

## A different constraint on log-typical shells of an infinite candidate

Use the established rank-gap conclusion from [StationaryRankSlopeCollapse.md](StationaryRankSlopeCollapse.md). If an infinite ordinary \(B_3\) row is globally cubically bounded, the proportion of ranks \(i\in[N,2N)\) with \(a_{i+1}-a_i>\epsilon N^2\) tends to zero in logarithmic mean for every fixed \(\epsilon>0\), uniformly over windows of diverging logarithmic length. A bounded run of steps has the same conclusion, by summing over finitely many shifts. The following deductions use this infinite-row input.

Use the two families of edges of consecutive ranks \(4j\to4j+1\) and \(4j+2\to4j+3\) in the shell, discarding boundary edges. Their endpoint roles are disjoint. At a typical scale each family has order \(N\) edges of physical gap at most \(\epsilon N^2\), with a vanishing exceptional fraction. There are only \(2\epsilon N^2+1\) possible sums of two good gaps. For any fixed \(R\), at most \(R(2\epsilon N^2+1)\) pairs of good edges can belong to a fiber of size at most \(R\). First taking the logarithmic limit and then \(\epsilon\downarrow0\) gives two statements on the same scales. The fraction of *all* records in fibers of size at most \(R\) tends to zero in moving logarithmic mean. The number of genuine site-disjoint comparisons between two records divided by \(N^2\) diverges in logarithmic probability. Each individual fiber is itself a matching of four-site records.

There is a finite inequality before any limit or order assumption. Let an injective four-sum-preserving map carry any subset of a true \(B_3\) row to the cubic moment curve over \(\mathbb F_p\). Suppose \(M\) vertex-disjoint increasing physical edges have gaps at most \(H\) and the oriented parameter differences of those edges all lie in \(J\subseteq\mathbb F_p\). Divide the edges evenly into two types. Their \(L=\lfloor M/2\rfloor\lceil M/2\rceil\) pair records use four disjoint endpoint roles. The number of genuine comparisons is at least \(L^2/(2H)-L\). For each such ordered comparison the four offsets lie in \(J,J,-J,-J\), respectively; their sum in the field is zero. There are exactly \(E^+(J)=|\{u+v=w+x:u,v,w,x\in J\}|\) offset choices, including irrelevant zero choices. The conic bound and injectivity give \(L^2/(2H)-L\le2p^2E^+(J)\). Consequently
\[
 M\ll 1+\sqrt H+\left(Hp^2 E^+(J)\right)^{1/4}.
\]
This inequality only needs preservation of the tested four-sum equalities. It is uniform over the location of the finite row, the field, and the palette.

In particular, for every fixed \(k\) and \(p\le CN\), on logarithmically typical scales *every* such embedding of *every* positive-density retained subset sends a vanishing fraction of consecutive retained edges into any palette of \(k\) field increments. If a positive fraction entered a palette, discard a sufficiently small fixed proportion of long original rank steps and the vanishing fraction crossing bad short gaps as in the next paragraph (choose the original rank cutoff sufficiently large for the claimed positive fraction). A matching retains at least one third of any selected adjacent edges. Applying the displayed bound with \(H\ll_\alpha\epsilon N^2\) and \(E^+(J)\le k^3\), then letting \(\epsilon\downarrow0\), contradicts that fixed fraction. The quantifiers permit both the map and the palette to be selected after observing the entire shell. In particular its total absolute parameter variation divided by \(N\) must diverge in logarithmic probability when the field representatives are taken in their natural order.

This excludes a model with arbitrary deletion of a fixed positive fraction of the sites. Fix \(\alpha,C>0\). The scales at which some subset of at least \(\alpha N\) sites in this shell admits an injective, order-preserving Freiman map of order four to the parameter-ordered moment curve over a prime field of size \(p\le CN\) have zero upper logarithmic Banach density. Here preserving order means that the image parameters have increasing standard representatives, and the Freiman implication required is that a true equality of four sums on the subset gives the three moment equalities on the images. Decreasing order works as well. In the retained order take disjoint consecutive pairs and divide them into two alternating types. Each has at least \(\alpha N/5\) members for large \(N\), with four disjoint endpoint roles. All but \(\alpha N/50\) of the pairs have original rank difference at most \(100/\alpha\), since the sum of their rank differences is at most \(N\). All but another \(\alpha N/50\) have parameter difference at most \(100C/\alpha\), as the image intervals are disjoint. With \(\epsilon\) fixed and the bad original single-step ranks removed, both types retain \(\gg_\alpha N\) edges of physical gap at most \(100\epsilon N^2/\alpha\) on typical scales. The number of removed bounded-step pairs is at most the number of bad ranks, uniformly in the chosen subset, since their rank intervals are disjoint.

Consequently the surviving two-edge comparisons number \(\gg_\alpha N^2/\epsilon\) for small enough fixed \(\epsilon\), by Cauchy and diagonal subtraction. Their eight true sites are all distinct, and the four matched parameter differences lie in a palette of size \(O_{\alpha,C}(1)\). Injectivity prevents identifying different ordered comparisons. The conic upper bound makes their total \(O_{\alpha,C}(p^2)=O_{\alpha,C}(N^2)\). Choosing \(\epsilon\) small gives the contradiction. More generally one only needs two such large disjoint-endpoint edge families for which the signed parameter step palette has bounded size; the palette may change with the scale and need not consist of short field offsets. One can replace the ordered hypothesis by image parameter variation \(O(N)\) in the retained order, by the same counting argument.

This obstructs incidence-preserving charts of bounded variation for subsets selected *after seeing the shell*. Single finite integer donors do realize the smaller local collision order, as above. The theorem does not rule out unordered parameter embeddings, or maps preserving only triple uniqueness. For example, the small-radix coordinate *self-chart* in SelfChartDirectionSieve.md has a verified no-spurious-triple property, which does not imply preservation of physical four-sum identities under carries.

The adjacent executable enumerates all 54,000 four-role words on the 61-site chart, checks every five-slot projection of their genuine comparisons, tests site-disjoint fibers on the 151-site donor, and exhausts all modular offset quadruples at primes \(5,7,11,13\). The separate limited-independence section is also checked for orders two through five. It is a native audit and a proof on paper, with no kernel receipt for the general statements.
