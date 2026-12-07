# Critical finite donors with large algebraic complexity and small plane fibres

Low-degree algebraic avoidance of a complete finite chart is compatible with a bounded top-coordinate moment. Two constructions make the distinction precise. The second uses the *actual prime-field three-superdigit chart* of an ordinary integer row, rather than identifying the additive group of an extension field with a cyclic prime field. In both constructions the diameter is \(O(n^3)\). The count bound at all earlier ranks in the original Erdős problem is a stronger condition.

## An explicit extension-field model, in every order

Fix \(h\ge2\), a prime power \(r\) of characteristic \(>h\), and \(q=r^h\). In \(\mathbb F_q^h\) take
\[
 X=\{(t,t^{2r},t^{3r^2},\ldots,t^{h r^{h-1}}):t\in\mathbb F_q\}.
\]
Coordinatewise inverse Frobenius recovers the power sums of degrees \(1,\ldots,h\). Newton's identities recover the characteristic polynomial of each \(h\)-multiset, so \(X\) is an ordinary modular \(B_h\). It has \(q\) sites.

* Every affine hyperplane meets \(X\) in at most \(h^h\) sites. More precisely, if \(k\) is the largest nonzero coefficient index in its defining linear functional, the bound is \(k^h\).
* The *least total degree* of a nonzero \(\mathbb F_q\)-polynomial vanishing on all of \(X\) is **exactly \(r=q^{1/h}\)**. In particular the order of this least degree is as large as dimension counting permits for \(q\) unrestricted points in \(h\)-space.
* Every nonzero polynomial of degree \(d<r/h\) meets \(X\) at most \(hd q/r\) times. This order in \(d\) and \(q\) is attained up to constants depending on \(h\), for \(d\) from a fixed constant through the natural range.

For the hyperplane statement, put \(s_i=t^{r^i}\) for \(0\le i<h\). Raise the hyperplane equation to all \(h\) cyclic powers of Frobenius. For each variable in turn these equations express its \(k\)-th power as a polynomial of total degree \(<k\) in the \(h\) variables. Successively reducing total degree shows that the quotient algebra over \(\mathbb F_q\) is spanned by the \(k^h\) monomials with each exponent \(<k\). Evaluation on distinct solutions is onto a product of copies of the field (polynomial point interpolation), proving the bound. This argument includes nonreduced common zero schemes.

For the exact degree, a monomial indexed by \((m_1,\ldots,m_h)\) restricts to exponent \(\sum j r^{j-1}m_j\) of \(t\). Two different monomials of degree \(<r\) cannot have congruent exponents modulo \(q-1\). Indeed their signed difference vector \(u\) has positive and negative mass at most \(r-1\), and interchanging the monomials lets one write
\[
       \sum_{j=1}^h j r^{j-1}u_j=M(r^h-1),\qquad 0\le M<h .
\]
Modulo \(r\), \(u_1=-M\) or \(r-M\) within the allowed range. In the latter case \(M>0\), and the remaining positive mass is at most \(M-1\). The left side is at most \(r-M+h r^{h-1}(M-1)<M(r^h-1)\). In the first case divide out \(r\). Successive reductions modulo \(r\) force \(u_2=\cdots=u_{h-1}=0\), since \(j\) is a unit modulo \(r\) and \(|u_j|<r\). Finally \(h u_h=Mr\) gives \(u_h=M=0\). Distinct multiplicative characters \(t^e\) on \(\mathbb F_q^*\) are linearly independent over the field (or use the univariate root bound). In degree \(r\) the equation \(X_h^r-X_1^h=0\) works.

For \(d<r/h\), the restricted univariate polynomial is nonzero with degree at most \(h d r^{h-1}\), giving the finite zero count. To see the order can occur, put \(J=\mathrm{lcm}(1,\dots,h)\). The polynomial
\[
       \sum_{j=1}^h X_j^{J/j}
\]
evaluates to \(\operatorname{Tr}_{\mathbb F_q/\mathbb F_r}(t^J)\), which has only \(r\) possible outputs. The \(k\) largest fibres together contain at least \(kq/r\) sites for \(1\le k\le r\); multiplying the corresponding \(k\) nonzero translates gives a polynomial of degree \(kJ\). For \(h=3\), \(J=6\).

For prime \(r\), expand each \(\mathbb F_q\) coordinate into its \(h\) basis digits in \([0,r-1]\) and use radix \(b=h(r-1)+1\) to flatten the \(h^2\) digits. The resulting integer row has diameter \(< b^{h^2}=O_h(q^h)\) and is \(B_h\), because digit sums do not carry. First applying any invertible \(\mathbb F_q\)-linear coordinate change leaves the same conclusion. The top superdigit in radix \(b^h\) is an injective encoding of one nonzero field linear form, so every one of its fibres still has at most \(h^h\) sites. In particular a physical interval of length \(H\) holds at most \(h^h(2+H/b^{h(h-1)})\) donor sites. A bounded top \(3/2\) moment for \(h=3\) follows immediately. Algebraic degree measured over \(\mathbb F_q\) is distinct from algebraic degree measured after this integer encoding over a prime field.

## Avoiding all surfaces in the ordinary three-digit prime chart

For each fixed \(d\ge1\) and \(0<\epsilon<1\) there are arbitrarily large \(n\), with ordinary integer \(B_3\) rows inside \([0,C_{d,\epsilon}n^3]\), for which the following hold simultaneously:

1. Group their actual no-carry digits into three base-\(B\) superdigits, with \(B\asymp_{d,\epsilon} n\). In a prime field \(\mathbb F_P\), \(3B<P<6B\), the superdigits form an ordinary three-coordinate \(B_3\) chart.
2. Every nonzero degree-\(\le d\) polynomial over this prime field vanishes on at most \(n^\epsilon\) sites of the chart. This includes surfaces chosen after seeing the entire row, with reducible polynomials and arbitrary coefficients, and curves pulled back through any plane projection.
3. The physical top superdigit takes any one value at most three times. Its normalized \(3/2\) moment \(P^{-1}\sum_z m_z^{3/2}\) is bounded.

Here is a proof. Write \(N=\binom{d+3}{3}\). Fix integers \(k>(N-1)/\epsilon\) and \(L>\max(k,(k-1)/\epsilon)\). Let \(r>3\) tend through primes, \(n=r^L\), and use the ordinary field moment chart \(t,t^2,t^3\) over \(\mathbb F_n\). In each of its three coordinates apply an *independent* uniformly random \(\mathbb F_r\)-linear invertible map. The chart stays \(B_3\). In a fixed \(\mathbb F_r\)-basis encode each resulting field element by \(L\) ordinary digits in radix \(b=3(r-1)+1\), obtaining a common set \(S\subset[0,B)\) of \(n\) distinct codes, where \(B=b^L\). Use the three codes as successive superdigits. The same no-carry argument proves the integer and prime chart assertions, including the top bound since each equation \(t^3=v\) has at most three roots. Bertrand's postulate gives the prime. The constant in the diameter bound is allowed to depend on \(L\).

For a fixed nonzero polynomial \(F\) of degree \(\le d\), Schwartz–Zippel gives at most \(d|S|^2\) zeros in \(S^3\). Call an ordered \(k\)-tuple of source parameters independent if their images under each \(t\mapsto t^j\), \(1\le j\le3\), form an \(\mathbb F_r\)-linearly independent list. The random image in one coordinate is uniform among independent lists. Its law is bounded above by \(\prod_{i<k}(1-r^i/n)^{-1}\le2\) times the iid uniform law for large \(r\). By independence across coordinates, the probability all \(k\) output points land in \(F=0\) is at most \(8(d/n)^k\). Thus the expected number of such independent tuples in one surface is at most \(8d^k\).

If \(m\ge12r^{k-1}\) source sites lie on a surface, at least \((m/2)^k\) ordered tuples in it are independent. At step \(i<k\), each previously spanned \(i\)-space contains at most \(r^i\) field elements, and each such element has at most \(j\) preimages under \(t^j\). Across the three coordinates at most \(6r^{k-1}\) sites are forbidden, including repeated sites and zero. There are \(O(P^{N-1})=O_{d,L}(n^{N-1})\) polynomials up to nonzero rescaling. Markov and the union bound therefore give
\[
       \Pr\{\text{some surface contains at least }m\}
            \ll_{d,L,k}n^{N-1}m^{-k}.
\]
Take \(m=\lceil n^\epsilon\rceil\); the estimate tends to zero. In particular this is a sparse-polynomial upper incidence theorem in the *actual ordinary digit coordinates*, not only in the auxiliary extension field. It concerns terminal diameter; the bounded top fibre explicitly prevents a cubic count lower bound across all smaller physical windows.

## Exact finite examples

The adjacent extension-field replay checks all 333,375 unordered triple sums at \(q=5^3\), and all 6,784,540 at \(q=7^3\). It enumerates all projective directions, giving largest observed plane sizes 5 and 20 respectively, and verifies least surface degrees 5 and 7 by the exact monomial restriction.

The separate prime-chart replay fixes explicit \(3\times3\) basis matrices over \(\mathbb F_5\), takes \(n=125\), \(b=13\), \(B=2197\), \(P=6599\). The 333,375 integer triple sums are distinct, the largest top fibre has one site, and there are no collinear triples. Every prime-field plane meets the chart in at most seven sites, by exhaustive enumeration of all 313,477 planes determined by three noncollinear sites together with the line test. The 120 degree-\(\le7\) monomials have full column rank on the chart; in degree eight the 165 monomials have rank 125. Its least degree of an ambient vanishing polynomial is therefore exactly eight, the largest possible for any 125 points in three-space. These are native finite receipts, independent of the general proofs above.

The [physical top-coordinate endpoint test](PhysicalChartEndpointMoment.md) applies separately to comparisons with an ambient infinite integer row. The constructions here give actual cubically sized donors with little low-degree structure and bounded endpoint moments; they do not give an infinite \(B_3\) row of bounded cubic price.

## One true infinite row at selected endpoint scales

For each fixed \(d,\epsilon\), the preceding prime-chart benchmark can be attained in *one* increasing ordinary \(B_3\) row at arbitrarily many growing endpoints. Start with any finite ordinary \(B_3\) seed \(E\subset[0,W]\). Choose the new prime \(r\) sufficiently large, with \(W<B=b^L\). Use the independent chart codes \(z_1,z_2,z_3\) of \(t,t^2,t^3\) constructed above. Choose the ordinary physical superbase \(B'=16B\) and put the new sites at
\[
      (B')^2 z_1+B'z_2+4B+z_3.
\]
All the old sites are lower. In any true triple sum having \(j\) new sites, the sum of the least superdigits lies in \([4jB,4jB+3B)\). These four intervals are disjoint and lie below \(B'\); the two higher codes do not carry either. Thus the new site count matches in any collision. For \(j\le2\) the two higher superdigit sums, after decoding their base-\(b\) digits, recover the first two field power sums and hence the fresh multiset. The old residual is unique. For \(j=3\) the third code recovers the third power sum as well. This proves the full union is ordinary \(B_3\), including repeats and old-only comparisons.

Use any prime \(3B'<P'<6B'\) for the actual self-chart; in choosing the random output bases run the same surface argument with this prime. It still has \(P'\asymp_L n\). Permuting the three columns and translating one by \(4B\) is an invertible affine coordinate change over \(\mathbb F_{P'}\), so the surface bound holds for the new sites unchanged. The physical top superdigit \(z_1\) is injective in \(t\). All the old points have top code zero. By taking \(r\) sufficiently large compared to the preceding seed, assume \(|E|\le\min(n^\epsilon,n^{1/2})\). Then *every* degree-\(\le d\) surface on the entire true prefix meets it in at most \(2n^\epsilon\) sites and \(P'^{-1}\sum m_z^{3/2}=O_L(1)\), even though the zero fibre now contains the old prefix. Every new stage fits in \([0,C_Ln^3]\). Iteration gives a single \(B_3\) row with positive upper normalized cubic count. Taking also \(|E|/B^{1/3}\to0\) forces the lower normalized count to vanish along the intervening heights \(B\), before any point of the new block appears. This distinguishes compatibility at an unbounded sequence of endpoints from compatibility at all ranks.
