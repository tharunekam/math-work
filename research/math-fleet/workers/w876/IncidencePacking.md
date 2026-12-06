# Packing the within-block differences in R1.H1

For a finite set of marks \(B\) write \(\Delta(B)=\{b-a:a,b\in B,\ a<b\}\), using ordinary integer differences. The registered R1.H1 asks for sufficiently many marks in every prefix and uniqueness of all differences taken within dyadic blocks. A sufficient finite version takes \(t_j\asymp 2^{j/2}/j^c\) marks in each complete dyadic block after a fixed start. The previous complete block supplies the cumulative lower bound at cutoffs inside the next one, with a constant absorbed by the allowed power of the logarithm. After translating each row to start at zero, the difference condition is that of a generalized difference triangle set. The additional requirement here is that row \(j\) fits in a prescribed window of width \(2^j\). Definition 4.2 of Chee, Dau, Ling, and Ling allows varying row sizes and measures the largest diameter of the family. [Chee et al., *Linear Size Optimal q-ary Constant-Weight Codes and Constant-Composition Codes*](https://doi.org/10.1109/TIT.2009.2034814)

## Exact matching for a single extension

Suppose all previous rows \(B_i\) are internally Sidon and their sets \(\Delta(B_i)\) are pairwise disjoint. Start with an internally Sidon candidate ruler \(R\) in the new window. For each candidate mark \(r\in R\) make the labeled hyperedge

\[
 H_r=\{(i,r+a):a\in B_i\}.
\]

A subset \(S\subseteq R\) preserves the required difference property exactly when the hyperedges indexed by \(S\) are pairwise disjoint. Indeed, for \(r<s\), a shared resource means \(r+b=s+a\) for \(a,b\) in one earlier row, equivalently \(s-r=b-a>0\). Existing collisions have been excluded by hypothesis, and the new row inherits internal Sidonicity from \(R\).

Any two distinct edges meet in at most one resource, since the earlier rows jointly realize \(s-r\) at most once. Equivalently, two distinct resources cannot occur together in two edges. The resulting incidence graph has no cycle of length four. It has exactly \(|R|\sum_i|B_i|\) incidences, which can be generated directly from the coordinates. Maximum matching in this hypergraph still requires a combinatorial argument or an exact finite search.

## An explicit fractional packing

For a finite range of indices \(j\ge J\), take individually Sidon pools \(R_j\) of sizes \(n_j\asymp2^{j/2}\), for example suitably translated finite Singer rulers of prime order. Associate a variable \(z_{j,S}\ge0\) to every \(t_j\)-subset of \(R_j\). Impose one choice per row and unit capacity on each positive distance:

\[
 \sum_S z_{j,S}=1,\qquad
 \sum_{j,S:\,h\in\Delta(S)}z_{j,S}\le1\quad(h\ge1).
\]

Integral solutions choose actual rows. The linear programming relaxation has an explicit feasible point for every fixed \(c>1/2\) and sufficiently large \(J\). Set \(z_{j,S}=\binom{n_j}{t_j}^{-1}\). Each distance occurs at most once in a given pool, so its total load is at most

\[
 \sum_{j\ge J}\frac{t_j(t_j-1)}{n_j(n_j-1)}
 \ll\sum_{j\ge J}j^{-2c}.
\]

The bound tends to zero with \(J\), uniformly in the finite horizon. Within any single pool, if two distinct distances both occur, their probability of simultaneous use is \((t_j)_a/(n_j)_a\), where \(a=3\) if their two witness pairs share a mark and \(a=4\) otherwise. Here \((t)_a\) denotes the falling factorial. These are separately computable marginals.

## Arbitrarily small fractional loads can coexist with infeasibility

Take \(m\ge4\) translated copies of a single Sidon ruler with \(n=m^3\) marks and ask for \(t=2m^2\) marks in each copy. The uniform relaxation loads every possible distance by \(m(t)_2/(n)_2<4/m\). For an integral choice, translate each selected set back to its original ruler labels. Every two chosen supports must then share at most one label: two shared labels would repeat their positive integer difference in the two copies.

Let \(k_x\) count the supports containing label \(x\). The number of marks chosen with multiplicity satisfies

\[
 mt\le n+\sum_x (k_x-1)_+
 \le n+\sum_x\binom{k_x}{2}\le n+\binom m2 .
\]

But \(mt=2n>n+\binom m2\). This example uses equal row sizes and a fixed translated template. It shows that even arbitrarily small distance loads do not, by themselves, imply an integral packing of finite Sidon pools. Establishing the necessary simultaneous choices for the dyadic growth schedule remains open.
