# A one-fiber signed-packing barrier

Date: 2026-12-04  
Worker: w34 / Erdos241.erdos_241  
Status: written proof using a primary hypergraph edge-coloring theorem; not Lean-formalized.  
Scope: a countermodel to a proposed strengthening of the abstract signed-packing relaxation. The underlying label set is an arithmetic progression and is not B3. This is not a counterexample to Erdos241.

## 1. Purpose

The signed-packing argument gives a strict gap below the coefficient2 for proper shifted sixth-energy representations over real labels. A possible stronger target would be coefficient1.

This note shows that the abstract information used in the one-fiber packing theorem cannot force coefficient1, even if all of the following are imposed:

- the labels are distinct real numbers;
- every block consists of two disjoint triples;
- all blocks have the same exact real signed sum;
- blocks are unweighted and integral;
- two distinct signed six-sets intersect in at most two signed coordinates.

There exist such families F with
\[
 36|F|\ge(22/15-o(1))m^3.
\]
Consequently a successful B3 argument must use additional global information, such as uniqueness of all triple sums or compatibility among different shifted fibers.

## 2. Arithmetic-progression family

Let
\[
 A_m=\{0,1,\ldots,m-1\}.
\]
Let B_m consist of all ordered pairs (P,Q) of disjoint three-element subsets of A_m satisfying
\[
 \sum P-\sum Q=1.
\]
The individual P and Q are unordered; their positive/negative roles are ordered.

Write S_m=36|B_m| for the number of ordered six-tuples with six distinct entries and signed sum1.

### 2.1. Total number of blocks

The number of all ordered six-tuples, allowing repetitions, with signed sum1 equals
\[
 [z^{3m-2}](1+z+\cdots+z^{m-1})^6.
\]
Indeed, replace each of the three negative entries y by m-1-y.

For m>=2, expanding (1-z^m)^6/(1-z)^6 gives
\[
 [z^{3m-2}](1+\cdots+z^{m-1})^6
 =
 \binom{3m+3}{5}
 -6\binom{2m+3}{5}
 +15\binom{m+3}{5}.
\]
Its leading term is
\[
 \frac{3^5-6\cdot2^5+15}{5!}m^5
 =\frac{11}{20}m^5.
\]

Tuples with any repeated entry contribute O(m^4). For each of the fifteen pairs of positions, imposing equality leaves five variables and one nontrivial linear equation. If the positions have the same sign, an unfixed variable still has coefficient+-1. If they have opposite signs, the common variable cancels, leaving a four-variable equation with signed sum1 and one additional free common value. Either case gives at most m^4 solutions. Therefore
\[
 S_m=\frac{11}{20}m^5+O(m^4),
 \qquad
 |B_m|=\frac{11}{720}m^5+O(m^4).
\]

### 2.2. Signed-triple peak

For A_m, the maximum number of ordered solutions to
\[
 x+y-z=s
\]
is the central coefficient of (1+z+...+z^{m-1})^3, namely
\[
 \left\lfloor\frac{3m^2+1}{4}\right\rfloor.
\]
For even m it is 3m^2/4, and for odd m it is (3m^2+1)/4. The same upper bound applies to ordered positive triple sums after a translation of the coefficient index.

The formula follows directly from the piecewise quadratic coefficients of the cube of the interval polynomial; only the upper bound (3m^2+1)/4 is needed below.

## 3. Fractional signed packing

Give every block in B_m the weight
\[
 w_m=\frac{8}{3m^2+1}.
\]

Fix a mixed signed triple of type ++-. Completing it to a block means choosing one further positive element and an unordered distinct negative pair. The signed-sum equation has the form y+z-x=s. Each unordered distinct pair contributes two ordered representations, so the number of completions is at most
\[
 \frac12\cdot\frac{3m^2+1}{4}
 =\frac{3m^2+1}{8}.
\]
The restrictions that the six labels be distinct can only reduce this number. The same argument applies to type +--.

Thus every mixed signed triple has total covering weight at most1. A pure signed triple (+++ or ---) has at most (3m^2+1)/24 completions, since a distinct unordered triple contributes six ordered representations. Its total covering weight is at most1/3.

The weighted proper ordered mass is
\[
 36w_m|B_m|=w_m S_m
 =\left(\frac{22}{15}+o(1)\right)m^3.
\]
The fraction of the mixed-triple capacity covered, counting weight, is
\[
 \frac{18w_m|B_m|}{m(m-1)(m-2)}
 \longrightarrow\frac{11}{15}.
\]

The covariance proof of the strict coefficient gap extends to nonnegative weights: define deficits as one minus total covering weight, and use weighted Gram and signed-mean matrices. All of its counting identities remain valid. Hence the weighted model already shows that those identities alone cannot imply coefficient1.

The next section removes the weights and enforces the full signed-intersection condition.

## 4. Integral signed packing using all twenty triples

Construct a hypergraph H_m as follows.

Its vertices are all signed three-element subsets of A_m whose underlying labels are distinct. All eight sign assignments are allowed. Thus
\[
 N_H=8\binom m3=\Theta(m^3).
\]

For each block (P,Q) in B_m, make one hyperedge consisting of all
\[
 \binom63=20
\]
signed triples contained in the signed six-set P^+ union Q^-.

Including all twenty triples, rather than only the eighteen mixed ones, is essential: a matching in H_m then guarantees that any two selected signed six-sets intersect in at most two signed coordinates. It also prevents repetition of the positive or negative triple.

Each hyperedge has exactly twenty distinct vertices. Two blocks cannot give the same hyperedge, since the union of its twenty triples recovers the signed six-set and hence the block. Moreover,
\[
 |E(H_m)|=|B_m|=\frac{11}{720}m^5+O(m^4).
\]

### 4.1. Maximum degree

The mixed-vertex calculation in Section3 gives
\[
 \deg(T)\le\frac{3m^2+1}{8}
\]
for every mixed signed triple T. For pure signed triples the stronger bound (3m^2+1)/24 holds. Hence
\[
 \Delta(H_m)\le D_m:=\left\lceil\frac{3m^2+1}{8}\right\rceil
 =\left(\frac38+o(1)\right)m^2.
\]

### 4.2. Maximum codegree

Take two distinct hypergraph vertices T_1,T_2.

If their union assigns both signs to the same underlying label, or contains more than three labels of one sign, no block contains both.

Otherwise their union fixes four, five, or six distinct signed coordinates.

- With four fixed coordinates, at most two labels remain. Their coefficients in the signed-sum equation are+-1. Choosing one remaining label determines the other, so there are at most m completions. If opposite signs require the same value, the disjointness condition excludes that completion; it cannot create extra solutions.
- With five fixed coordinates, the final label is uniquely determined, so there is at most one completion.
- With six fixed coordinates, the block is already determined, so there is at most one completion.

Therefore
\[
 \Delta_2(H_m)\le m.
\]
In particular, the maximum codegree is o(D_m).

### 4.3. Primary theorem and its hypotheses

Use Corollary1.6 of:

Dong Yeap Kang, Daniela Kühn, Abhishek Methuku, and Deryk Osthus,
*New bounds on the size of nearly perfect matchings in almost regular hypergraphs*,
arXiv:2010.04183v2, 19 October2024, PDF page3.

Primary source: https://arxiv.org/pdf/2010.04183

The corollary is stated for fixed uniformity k>=3, maximum degree at most D, codegree at most C<=D^(1-gamma), and D>=exp((log N)^mu), for fixed positive admissible gamma,mu,eta. It gives chromatic index at most
\[
 D+D(D/C)^{-1/k-\eta}.
\]
No minimum-degree or approximate-regularity condition is present in this corollary.

Apply it with
\[
 k=20,\quad D=D_m,\quad C=m,\quad
 \gamma=1/4,\quad\mu=1/2,
\]
and any sufficiently small fixed eta>0 allowed by the corollary. For example eta=1/100000 is below
\[
 \frac{k-2}{k(k^3+k^2-2k+2)}
 =\frac{18}{167240}
\]
at k=20.

All hypotheses hold for sufficiently large m:

- N=N_H=Theta(m^3) tends to infinity.
- D_m=Theta(m^2) exceeds exp(sqrt(log N_H)).
- m<=D_m^(3/4).
- D_m/C tends to infinity.

It follows that
\[
 \chi'(H_m)\le(1+o(1))D_m.
\]

### 4.4. Selecting an integral family

An edge coloring partitions the edges into matchings. Its largest color class gives a matching F_m with
\[
 |F_m|
 \ge\frac{|E(H_m)|}{(1+o(1))D_m}
 =\left(\frac{11}{270}-o(1)\right)m^3.
\]
Translate these selected hyperedges back into their blocks (P,Q). They are integral, unweighted blocks, every signed sum is exactly1 over the reals, and their signed six-sets intersect pairwise in at most two signed coordinates.

Their proper ordered mass satisfies
\[
 36|F_m|\ge\left(\frac{22}{15}-o(1)\right)m^3.
\]

## 5. What the barrier establishes

The arithmetic-progression label set is not B3. The selected family is only a subset of its shifted triple-pair representations. In particular, it does not impose uniqueness of all triple sums of the underlying set.

The result therefore does not refute the proposed B3 bound E6(t)<=m^3+O(m^2). It refutes that bound for the abstract class defined only by one-fiber signed packing, integrality, and constant real signed sum. These properties allow a leading coefficient at least22/15.

A next argument must retain additional global B3 information. Examples include injectivity of the sum map on every triple multiset, the exact sixth energy at zero, or constraints coupling different shift fibers. Further optimization of the same one-fiber covariance and packing relaxation cannot by itself establish coefficient1.
