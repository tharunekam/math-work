# Stability of the disjoint-clique distance formula

W852 and W16. Fix any field and allow arbitrary directed matrix entries and arbitrary diagonal. Charge one unit for an unordered pair when either off-diagonal entry misses the graph target. Let a graph consist of an arbitrary finite graph together with any number of disjoint, nontrivial cliques. Let a rank-at-most-k matrix have q errors, and let D be the optimum for this graph at this rank.

There is a constructive rounding to a matrix of rank at most k and score at most q which is block diagonal at all the distinguished cliques. Each such clique becomes either an all-ones block or a zero block. The symmetric difference of the initial and final sets of erroneous unordered pairs has size at most

    (3 + 2√2) (q − D).

The number of matrix entries whose actual field values change can differ from the number of error statuses that change. All bounds below count statuses.

## Rounding one clique

Let b be its number of unordered pairs, i its internal errors, h=b−i its correct internal pairs, and c its erroneous crossing pairs. Give each clique vertex u the number d(u) of its erroneous crossing pairs. Their sum is c.

If 2h² ≤ c², replace the clique and its cross blocks by zero. Its rank fits the original budget by restriction to the old block. This clears c errors and introduces h. The numbers A cleared and B newly introduced satisfy 2B²≤A².

If 2h²>c², pick a correctly fitted internal pair with the least product d(u)d(v). There are 2h good ordered pivots. Summing their products gives at most c², so their minimum P satisfies 2hP≤c². Therefore 2P²≤c². For c=0 this gives P=0 immediately. Use the unit pivot to replace the exterior by its Schur complement and adjoin an exact all-ones clique. Its rank is at most that of the input. The exterior correction touches at most P unordered pairs. The rounding clears at least i+c errors, and introduces at most P. Here too 2B²≤A².

When both c and h vanish, the zero block makes no status changes. Both branches use only exact field arithmetic and integer comparisons. The prescribed pivot always has value one, including in characteristic two.

## Distance to the initial support

In each step the symmetric difference has size A+B and the score decreases by A−B. Since B≤A/√2,

    A+B ≤ (3+2√2)(A−B).

An equivalent certificate with integers throughout is (A+B)²+(A−B)²≤6(A+B)(A−B). After simplifying, this is exactly 2B²≤A².

Once a clique has been processed, its crossing blocks are zero. Every Schur correction for a later clique therefore vanishes in the rows and columns of the already processed clique. The final matrix consequently has the claimed block form. The triangle inequality for symmetric differences bounds the total number of changed statuses by the sum over the individual steps. Their score decreases telescope to the initial score minus the final score, which is at most q−D.

A separate extremal example distinguishes closeness to an exact optimum. On the disjoint union of K_m and K_(m+1), at rank one, retaining only the smaller clique gives excess m. The unique optimal support keeps the larger clique. The two error sets have symmetric difference m², the sum of the two clique edge counts. Thus an unrestricted bound linear in excess for the distance to a globally optimal support is impossible.

The coefficient 3+2√2 is attained asymptotically relative to the score decrease of this particular one-step rule. Take a clique with b edges, fit all of them, choose c=ceil(√2 b) faulty crossing pairs into a sufficiently large exterior, and fit its exterior correctly. Such binary matrices exist over every field. The rule erases the clique. It changes b+c statuses and decreases the score by c−b, so the ratio tends to 3+2√2. This example concerns the decrease in that step. The infimum over all possible rounding procedures is a separate question.

## Recovering approximate solutions at the original rank

Let the original graph have n vertices and e edges. Add s disjoint cliques, each with b>e edges, and increase the allowed rank from r to r+s. The exact recurrence gives identical optima. Any fitting witness of score q for the new graph yields a witness of score at most q for the old graph. For q>e return the zero matrix on the original graph. Otherwise round the new cliques by the preceding procedure. Each sacrificed clique would cost b>q, so they all survive as independent all-ones blocks. The old block then has rank at most r and score at most q.

This is an approximation-preserving reduction with both L-reduction constants equal to one when matrices over the fixed field have an effective representation. The change in the number of vertices is linear for fixed s. Cliques of size n+1 always suffice when n≥1, and the smallest size with binom(m,2)>e suffices also when n=0. The decoding algorithm uses only actual matrix entries, their crossing degrees and the unit Schur pivots. At rank one, rounding the exterior matrix to its active-vertex clique also gives an explicit graph-editing solution.

## Single-clique incident statuses

For one specified clique, define δ=c+min(i,h), the distance of its incident error statuses to the nearer of the two pure patterns. Then δ≤(2+√2)(q−D). This is a statement about the incident pairs alone.

Write ε=q−D and α=1−1/√2. Zeroing the clique always gives ε≥c−h. If h>0, the Schur pivot also gives ε≥i+c−c²/(2h). If c=0 the bound follows by preserving a good pivot when one exists. If h=0 it follows by deleting the clique. Assume c,h>0.

When h≤i, first consider h≤c/2. Then c−h≥(c+h)/3. For h≥c/2 the Schur bound gives ε≥c+h−c²/(2h)≥(c+h)/3, since 4h(c+h)≥3c². Either estimate is stronger than ε≥αδ.

When i≤h and i≥c, the Schur bound gives ε≥i+c/2≥(c+i)/2. It remains to treat i≤h and i<c. Set w=c+i so c≤w≤2c. If h≥c²/(√2w), the Schur bound gives ε≥αw. Otherwise the deletion bound gives ε≥c−c²/(√2w)≥αw. The last inequality is equivalent to (w−c)(c−(√2−1)w)≥0, which follows from c≤w≤2c. Since 1/α=2+√2, all cases give the assertion.

## Finite replay

The independent verifier checks all directed matrices over F₂ of order four and over F₃, F₄ and F₅ of order three. In addition it checks 12,000 reproducibly sampled order-six matrices over each of F₂, F₃, F₄ and F₇. Each split uses both orientations of every pair, an arbitrary diagonal, direct Gaussian elimination before and after the chosen repair, and all old binary graph targets. It makes 4,906,512 component choices on 2,348,488 matrices and verifies 8,380,048 graph scores. The test checks the radical-free integer inequality pointwise, including all zero-gain cases. At order four in characteristic two one case changes five statuses for a score decrease of one. These are finite checks of the constructive proof.

The scalar incident bound also passed every one of 32,084,318 realizable-size parameter triples in the stated audit range (the test imposes the clique edge count and allows any crossing count up to twice the number of clique edges plus its order). At order 21 it attained the ratio 297/87 for the arithmetic bound. The limit construction above demonstrates sharpness for the decrease produced by the stated rounding rule.
