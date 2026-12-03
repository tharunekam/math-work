# Exceptional smooth rectangles with no large clique among their certified entries

For a finite set \(A\) of distinct rationals, write \(A\mathbin{\hat+} A\) for its off-diagonal pair sums. The results below concern all possible rational operands, even if they are chosen after seeing the rectangle. They distinguish using a specified collection of smooth numbers from using its whole multiplicative group. They give no universal clique upper bound for a fixed prime support.

## A linear bound for a rectangle after thinning its long side

Let \(X,Y\subset\mathbf Z\) have sizes \(N,m\ge1\). There exists a subset \(X'\subset X\) with \(|X'|\gg (N/m^4)^{1/3}\) such that every \(A\) with \(A\mathbin{\hat+} A\subset X'+Y\) satisfies

\[
 |A|\le\max\{3,(m+5)/2\}.
\]

The same assertion holds after any common nonzero rational scaling or any common translation of the allowed pair-sum set, by correspondingly rescaling or translating the operands.

Put \(D=Y+Y-Y-Y\), of cardinality at most \(m^4\). Greedily enforce that \(x_1+x_2-x_3-x_4\in D\) for \(x_i\in X'\) implies equality of the two unordered multisets. Repetitions are allowed. With \(t\) elements selected, a violation involving a candidate \(x\) with nonzero net coefficient restricts it to one of \(O((t+1)^3 |D|)\) values: the net coefficient is in \(\{-2,-1,1,2\}\), with at most three old variables and a member of \(D\) on the other side. If the net coefficient is zero, cancel the candidate on both sides. Any remaining relation among fewer old terms can be padded symmetrically by an old element and is ruled out by the existing condition. Completely cancelled relations are trivial. A maximal greedy construction therefore has the stated size after adjusting the absolute constant.

Every \(w\in X'+Y\) has a unique \(X'\) label: equality of two representations gives \(x-x'\in Y-Y\subset D\), and one may pad by the same element. For each label \(x\) introduce a distinct formal basis vector \(e_x\). Let \(a_1,\ldots,a_n\) form a clique with all sums in the rectangle, \(n\ge4\). Assign \(F_{ij}=e_x\) when \(x\) labels \(a_i+a_j\). For each four distinct indices, equality of the sums in all three complementary pairings and the relative Sidon condition imply equality of the corresponding vector sums.

These rectangle identities imply \(F_{ij}=u_i+u_j\) for some vectors \(u_i\). In fact solve the three equations on indices 1,2,3 (for example \(u_1=(F_{12}+F_{13}-F_{23})/2\)), then set \(u_j=F_{1j}-u_1\). The four-index identities with 1,2,3 verify the equations joining 2 or 3 to any other index. The identities with 1,2 and two more indices verify the remaining equations.

If \(u_i\ne u_j\), then for every \(t\notin\{i,j\}\) the vector \(u_i-u_j=F_{it}-F_{jt}\) is a fixed nonzero difference of basis vectors. Its ordered pair of basis vectors is unique, so all those \(u_t\) coincide, say with \(u_0\). If both \(u_i,u_j\) differed from \(u_0\), applying the same argument to \(i\) and one of the regular indices would force \(u_j=u_0\) because at least one further regular index exists. Hence all but at most one vertex vector coincide, including the case where all coincide. All pair sums from at least \(n-1\) operands lie in one translate of \(Y\). Any \(b\ge2\) distinct rational operands have \(2b-3\) or more distinct restricted sums, by ordering them and using the increasing chain from the least two through the pairs containing the minimum, then the pairs containing the maximum. Thus \(2n-5\le m\).

## Products and quotients of bounded length

Assume all entries of \(X+Y\) are positive. Fix an integer \(h\ge1\). A word of length at most \(h\) is a product of at most \(h\) factors \((x+y)^{\pm1}\), with the empty word allowed. There is \(X''\subset X\) of size

\[
 |X''|\gg_h \min\{N,(N/m^{4h})^{1/(4h-1)}\}
\]

such that if each restricted sum of \(A\) is a word in entries of \(X''+Y\), then, for \(n=|A|\ge4\),

\[
 2n-3\le (6hm+1)^h.
\]

A common nonzero rational factor applied to every allowed word can again be absorbed in the operands. The exponent can be far from sharp. All constants in the thinning assertion may depend on fixed \(h\).

To construct the subset, consider the equation \(W_1+W_2=W_3+W_4\) among four words. Specify word lengths and exponent signs, a \(Y\) label for each factor, and the equality pattern among the at most \(4h\) long-side positions. There are \(O_h(m^{4h})\) possibilities. For each pattern in \(s\le4h\) distinct long-side variables, replace their numerical values by indeterminates \(T_1,\ldots,T_s\). On multiplying by the product of all denominator factors one obtains a polynomial of total degree at most \(4h\). An identically zero polynomial already gives an identity. Otherwise the elementary polynomial zero bound on a grid gives at most \(4hN^{s-1}\) exceptional ordered distinct tuples from \(X\). This bound follows by induction on the number of variables, expanding in the last variable, or by the usual Schwartz–Zippel lemma. Constant nonzero polynomials give no exceptional tuple.

Select each element of \(X\) independently with probability \(M/N\), where \(1\le M\le N\). The expected number of surviving exceptional tuples is at most \(C_h m^{4h}M^{4h}/N\), since each such tuple has distinct entries. Choose \(M\) a sufficiently small \(h\)-dependent constant times \((N/m^{4h})^{1/(4h-1)}\) whenever that is at least one. Then the expected size minus the expected number of bad tuples is at least \(M/2\). Remove one point from each surviving bad tuple, losing at most their number. In the small-parameter case the asymptotic size lower bound is automatic from a singleton, but it is possible that even a one-variable special numeric equality fails to lift on each possible singleton. In that case the asserted size/combinatorial conclusion still holds: every clique using a single long-side label has at most \((2m+1)^h\) distinct allowed words and hence obeys the stronger elementary bound \(2n-3\le(2m+1)^h\), regardless of lifting. The same singleton argument covers rounded cutoffs of bounded size.

For the chosen general subset every true numerical rectangle identity lifts. Assign to each numerical \(a_i+a_j\) one representing word and replace it by the corresponding rational function \(F_{ij}\) of independent variables \(T_x\), one per \(x\in X''\). By the vector argument's additive-identity step, there are rational functions \(u_i\) with \(F_{ij}=u_i+u_j\). Each \(u_i\) can be written as half the sum and difference of three words, hence uses at most \(3h\) variables. The chosen words have no poles at the selected input values because all rectangle entries are positive. Evaluating the three-term formula for each vertex recovers its numerical operand, so distinct numerical operands give distinct symbolic vertices. Its dependency set consists of variables on which the rational function actually depends, equivalently the variables on which its formal partial derivative is nonzero in characteristic zero.

These dependency sets are pairwise nested. If variables \(p,q\) belong respectively to the set differences for indices \(i,j\), then \(\partial_p F_{ij}\) and \(\partial_q F_{ij}\) are both nonzero but \(\partial_{pq}F_{ij}=0\). On the other hand a word is a product of functions of single variables, so it satisfies the identity \(F_{ij}\partial_{pq}F_{ij}=(\partial_pF_{ij})(\partial_qF_{ij})\). This contradicts the field property. Therefore their union uses only the at most \(3h\) variables in a maximal dependency set. Each word \(F_{ij}\) can be expressed using only this union without increasing its length. For any variable outside the union, its factors \((T_x+y)^{\pm1}\) combine to a constant rational function of that variable. By monicity and distinctness of the \(y\)'s each exponent cancels exactly, giving the constant one. There are at most \((6hm+1)^h\) words using the remaining variables, counting the identity as a padding symbol. Evaluating at the selected integers gives at most that many distinct numerical pair sums, proving the result.

## Consequences for the Erdős–Stewart–Tijdeman rectangles

Their Theorem 1, with short side of fixed size two, supplies for every large \(N\) a rectangle with long side \(N\) and a supporting prime count at most a fixed power of \(\log N\,\log\log N\). For fixed word length \(h\), the thinning above retains a positive power of \(N\), hence a long side larger than any fixed power of the support size. Yet the resulting certified words admit only a bounded-size restricted-sum clique, with a bound independent of \(N\).

Theorem 2 of the same paper allows \(m=\lfloor\theta\log N\rfloor\) and prime bound \(N^{h(\theta)+\varepsilon}\), with \(h(\theta)\le(1-\theta\log\rho(u))/u\) for each fixed \(u\ge1\) and Dickman's \(\rho(u)>0\). Their printed theorem is on page 44 and the definition on page 43. Taking fixed \(u\) large and then \(\theta,\varepsilon>0\) small makes the exponent below any prescribed positive constant. In particular, after either fixed-complexity thinning the long side can still exceed the certified number of primes by a fixed power of \(N\). The first theorem here bounds any clique using only the specified rectangle entries by \(O(\log N)\); the second bounds any clique using words of fixed length \(h\) by \(O_h((\log N)^h)\). No claim about the size of the full smooth clique number follows: allowed sums using unbounded word complexity, special rectangles deliberately chosen to resist thinning, and primes outside the certified formulas are outside these counterexamples. The theorems only exclude universal extraction from every such rectangle.

Primary source: P. Erdős, C. L. Stewart and R. Tijdeman, *Some Diophantine Equations with Many Solutions*, Compositio Math. **66** (1988), 37–56. [Author archive](https://www.renyi.hu/~p_erdos/1988-31.pdf).

The construction researcher independently checked both combinatorial theorems, including repeated variables, sampling and deletion, the four-vertex interpolation case, symbolic dependency nesting, rational-function cancellation, the singleton fallback and final evaluation. Root separately checked the mixed-derivative nesting and word count. These are handwritten supporting results.
