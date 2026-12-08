# Bounded additive representations in automatic sets

Let \(b,h\ge2\) and \(g\ge1\) be integers. Write \(r_{h,A}(m)\) for the number of unordered multisets of \(h\) elements of \(A\) summing to \(m\), allowing repetitions. Suppose the canonical base-\(b\) representations of \(A\subseteq\mathbb N\) form a regular language and \(r_{h,A}(m)\le g\) for all \(m\).

**Theorem.** If \(A\) is infinite, there are a positive rational \(\kappa\) and an integer \(s\ge1\), computable from its deterministic automaton, such that
\[
 |A\cap[0,X)|=\kappa(\log_b X)^s+O_A((1+\log X)^{s-1}),\qquad (h!)^{s-1}\le g .
\]
The multiplicity threshold for every \(s\) is exact, in every base \(b\). For \(h=2,g=1\), the increasing enumeration of \(A\) has \(\liminf a_{n+1}/a_n>1\).

This is an ordinary mathematical proof. The accompanying script checks exact finite instances. The earlier kernel-checked W388 result on read-once digit programs gives a width bound even when the program varies with digit position.

## The automaton

Use a deterministic automaton reading the most significant digit first, intersected with the regular language of canonical positive representations. Zero makes at most a single additional term in the counting function. Retain only states on some accepting path. Edges with different input symbols are counted separately, even when they have the same terminal vertex.

Every strongly connected component containing a cycle must be a single directed cycle. Otherwise some vertex has two different outgoing edges internal to the component. Following each edge and a return path produces two nonempty loops starting with distinct symbols. By repeating them to the least common multiple of their lengths obtain distinct equal-length loop words \(u,v\). Fix a path from the start to the vertex and a path from the vertex to an accepting state. Between them insert \(q\) freely chosen blocks \(u\) or \(v\). Pair each choice with its coordinatewise complement. The \(2^{q-1}\) different unordered pairs of integers have the same sum because in each block one summand contributes \(u\) and the other \(v\). Leading digits are legal by the canonical-language convention, and all words have equal length. For \(h>2\) append the same \(h-2\) copies of any fixed element of \(A\) to each pair. Taking \(q\) arbitrarily large contradicts the bound \(g\).

A productive path now traverses an acyclic sequence of components. Record the visited cyclic components in order, their entry and exit states, all connecting edges, and the final accepting state. Group the fixed residual segment of each simple cycle with the connecting path after it. This gives finitely many disjoint path families of the form
\[
 u_0 v_1^{n_1}u_1 \cdots v_j^{n_j}u_j,\qquad n_i\in\mathbb N,\quad |v_i|=\ell_i>0 .
\]
For a fixed family the exponent vector is recovered by counting complete turns in each component. Since the automaton is deterministic, all resulting words, within and across the families, are distinct. Their numerical values are distinct as well. Let \(s\) be the maximum \(j\), which is positive for an infinite set.

## Independent choices of suffix lengths

For one family with \(j\ge1\) cycles put \(D=\mathrm{lcm}(\ell_1,\ldots,\ell_j)\). Introduce independent digits \(e_i\in\{0,\ldots,h-1\}\), set \(e_{j+1}=0\), and take
\[
 n_i=N_i+D(e_i-e_{i+1})/\ell_i
\]
with integer \(N_i\ge D(h-1)/\ell_i\). These exponents are nonnegative. Distinct \(e\)'s give distinct exponent vectors by back substitution, hence distinct integers \(x(e)\) of \(A\).

Write \([w]\) for the numerical value of a digit string \(w\). For each repeated block,
\[
 [v_i^{n_i}]=[v_i](b^{\ell_i n_i}-1)/(b^{\ell_i}-1).
\]
After multiplication by the appropriate power of \(b\) for the suffix, every variable term in the concatenation formula has exponent equal, up to a fixed integer, to \(\sum_{k=i}^j\ell_k n_k\) for some \(i\). The chosen \(n_k\)'s make this \(\sum_{k=i}^j\ell_k N_k+D e_i\). There are rational constants \(c,\alpha_i\) such that
\[
 x(e)=c+\sum_{i=1}^j\alpha_i b^{De_i}.
\]

Construct \(h\) summands \(x(e)\) by assigning the \(h\) values of each coordinate once each. Index summands by the value in their first coordinate. In each of the other \(j-1\) coordinates choose an arbitrary permutation of the \(h\) values. All sums agree by the displayed expansion. The injectivity of \(e\mapsto x(e)\) and the first-coordinate indexing recover every permutation from the unordered multiset. Hence one integer has at least \((h!)^{j-1}\) representations. Taking the longest family proves the inequality. Increasing the baselines gives arbitrarily large such sums.

## Counting and sharpness

The number of exponent vectors with total word length at most \(n\) in any fixed \(j\)-cycle family is
\[
 \frac{n^j}{j!\prod_i\ell_i}+O((1+n)^{j-1})\qquad(j\ge1).
\]
Indeed, take unit cubes based at the nonnegative integer vectors satisfying the length bound. Their union lies between weighted simplices whose radii differ by at most \(\sum\ell_i\), after subtracting the common length of the fixed words. The zero-cycle families contribute a constant. Adding the leading coefficients of the longest families gives the claimed positive rational \(\kappa\). Rounding the digit length up or down around \(\log_b X\) changes this count by \(O_A((1+\log X)^{s-1})\).

For a matching example choose \(B=b^m>h\). Use precisely the positive integers with one digit \(1\) in each of the \(s\) residue classes of base-\(B\) digit positions modulo \(s\) and zeros at every other position. Recognizing the condition requires just finitely many states, also in base \(b\) by grouping digits from the least significant end. There are \(\Theta((\log X)^s)\) elements below \(X\). In an \(h\)-sum no carry occurs. The sum records the multiset of the \(h\) chosen positions in each of the \(s\) classes. Sort summands by their first-class choice, assigning ties arbitrarily. The ordered choices in each remaining class have at most \(h!\) possibilities. Consequently there are at most \((h!)^{s-1}\) unordered decompositions. Taking \(h\) distinct positions in each class attains equality.

## Gaps for automatic Sidon sets

When \(h=2,g=1\) there is one simple cycle on every infinite family of the decomposition. The values on such a family are \(a b^{\ell n}+c\) with rational \(a>0,c\), by the one-block formula. Positivity of \(a\) follows since the canonical word lengths grow without bound. Split the parameters into residue classes to use one common ratio \(Q=b^{\mathrm{lcm}\,\ell}\) for all families. By deleting finitely many initial terms and shifting the integer index in each family, normalize the leading constants to \([1,Q)\). Different families have disjoint value sets.

If two normalized leading constants coincide, a shared translation would give identical tails, contradicting disjointness. Distinct translations \(c,d\) would give \(x_n=aQ^n+c,\ y_n=aQ^n+d\) and \(x_n+y_m=x_m+y_n\) for any distinct large \(m,n\), with different unordered pairs. This contradicts the Sidon property. Thus the normalized leading constants are distinct. For all sufficiently large \(n\) the sorted order in a complete scale is their strictly increasing order. Successive ratios tend, cyclically, to the ratios of neighboring constants, including \(Q a_{\min}/a_{\max}\) at the scale boundary. Every one of these numbers exceeds one, which proves the claimed gap bound.

This excludes every single fixed-base automatic set as a witness for the dense infinite Sidon problem. The theorem places no restriction on arbitrary sets with no fixed recognizer of this kind.

## Related work

The polynomial-growth structure theorem for regular languages is classical. Bell, Hare and Shallit use sparse automatic sets and the competing-loops criterion in their work on automatic additive bases. The path decomposition is included above so that the numerical exponent and the factorial representation count can be checked without importing a language-theoretic classification. See [Bell, Hare and Shallit, *When is an automatic set an additive basis?*, Proc. Amer. Math. Soc. Ser. B 5 (2018), 50–63](https://doi.org/10.1090/bproc/37).
