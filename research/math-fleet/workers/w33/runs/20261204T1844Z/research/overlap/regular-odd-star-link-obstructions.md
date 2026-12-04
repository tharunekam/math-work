# The regular-odd star question: proved small cases and limits of the compression route

The full-direction theorem in `regular-odd-direction-hall.md` does not
automatically extend to replacements of a single vertex star. This note
separates three facts:

1. The first-neighborhood regularity equations prove star optimality for
   `lambda<=7`, including the attainable dimensions 1,4,16 in that range.
2. The raw signed star-crossing matrix is not a Clifford compression of
   norm at most sqrt(n), even in a genuinely regular odd graph on Q16.
3. A globally odd Q64 signing can be regular at a root and all its
   neighbors but admit a larger root star. This example is explicitly
   **not globally regular**, so the general regular-odd star question
   remains unresolved here.

All statements below are ordinary mathematics; the finite checks are
not Lean certificates.

## 1. Star links and the neighbor equations

At a root v, write `s_i` for its incident edge sign, and let P and M
be the positive and negative direction sets. Their sizes in a regular
positive odd signing are

\[
p=(n+\lambda)/2,\qquad m=(n-\lambda)/2,\qquad\lambda^2=n.
\]

Odd curvature makes the root-star conflict graph L bipartite between
P and M. For i in P and j in M, the two away-edge signs agree; put
their common sign into the p-by-m matrix B. Then B=+1 on L and B=-1
on the both-missing pairs. Within either sign class, the away signs in
the two orderings are opposite.

Regularity at every neighbor says its away-edge signed sum is lambda-1
for i in P and lambda+1 for i in M. Summing the positive-neighbor
equations cancels all terms internal to P and gives

\[
\sum_{i\in P,j\in M}B_{ij}=(\lambda-1)p=(\lambda+1)m.
\tag{1}
\]

Suppose weak Hall fails: take U subseteq M of size b, with its positive
neighbor set A of size a<=b-1, and put J=P minus A. All away signs
between U and J are negative. Summing the neighbor equations over U
and bounding the remaining external signs above by +1 gives

\[
\lambda+1\le 2a-\lambda-b.
\]

Summing instead over J gives

\[
\lambda-1\le a+m-2b.
\]

Therefore any failure must obey

\[
2\lambda+3\le b\le m-\lambda=(n-3\lambda)/2,
\qquad n\ge7\lambda+6.
\tag{2}
\]

Because n=lambda^2, (2) is impossible for positive integer lambda<=7.
Weak Hall is exactly the condition that P is a maximum independent
set of the bipartite star link: an alternative introducing U loses
all N_L(U), and conversely a deficient U gives an improvement. Hence
all stars are edge-optimal in these small cases. Regularity then makes
every changed equal-size star increase degree energy by twice the
number of removed edges. The argument does not settle lambda>=8.

## 2. The directional norm bound cannot hold for this star matrix

For attainable lambda>=4, lambda is a power of two, so both p and m
are even. Each row sum r_i of B is even, whereas its average from (1)
is the odd integer lambda-1. Thus

\[
\sum_i(r_i-(\lambda-1))^2\ge p,
\qquad
\|B\|^2\ge\frac{\|B1_M\|^2}{m}
 \ge\frac p m((\lambda-1)^2+1)
 =n+\frac2{\lambda-1}>n.
\tag{3}
\]

In particular, a norm bound sqrt(n-1), or even sqrt(n), is impossible
for this raw star matrix. Unlike the full-direction matrix, it is not
obtained by projecting one horizontal signed adjacency between two
vertex subsets.

### An explicit genuinely regular Q16 example

Take the four-block product of the Q4 3-regular odd graph whose missing
direction table is

```
3,1,2,1,0,0,2,3,3,2,0,0,1,2,1,3.
```

If `sigma_i^0(x)` denotes this base sign and p records the four block
parities, define the sixteen-dimensional sign in direction (i,a) by

\[
\sigma_{(i,a)}(x)=\sigma_i^0(p)\,\sigma_a^0(x_i).
\]

Same-block faces inherit the inner odd product; cross-block faces
inherit the outer odd product. Since each inner row sum is two, the
total row sum is twice the outer row sum, namely four. This is a
genuinely 10-regular odd graph on Q16, using the standard recursive
power-of-four construction already recorded in the w07 archive.

At root zero, its star matrix has the following rows: each of the first
three displayed rows occurs three times, and the final row once:

\[
\begin{pmatrix}
1&1&-1&1&1&1\\
-1&1&1&1&1&1\\
1&-1&1&1&1&1\\
-1&-1&-1&-1&-1&-1
\end{pmatrix}.
\]

Its Gram matrix has the blocks `12I_3-2J_3`, `4J_3`, and `10J_3`.
The two-dimensional constant-block restriction is `[[6,12],[12,30]]`.
Consequently

\[
\|B\|^2=18+12\sqrt2>16.
\]

All six missing directions have only nine retained neighbors. Thus
the full-direction expansion factor 5/3 would demand ten neighbors
and is also false for this star. Weak Hall still holds; the minimum
nonempty Hall ratio in this root link is 3/2. This is a counterexample
to the proposed stronger method, not to star optimality.

## 3. A radius-two Hall failure at n=64

Partition 64 directions into A,J,U,C of sizes 18,18,19,9. The current
positive directions are P=A union J (36 directions); the negative
directions are M=U union C (28 directions), giving lambda=8.

Construct a skew tournament matrix T as follows. Within A and J, use
the cyclic tournament on 19 vertices with vertex 18 deleted. Within U
use the cyclic tournament on 19 vertices, and within C the cyclic
tournament on nine. A cyclic tournament on odd order q has arc r->s
when `(s-r) mod q` belongs to `1,...,(q-1)/2`.

Set all cross arcs A->U, U->J, C->U, and J->C. Set J->A except for
the nine reversed arcs `A_(9+r)->J_r`, r=0,...,8. Finally, set A->C
except that `C_r->A_a` when `r=a mod9` or `r=(a+1) mod9`.

Every P vertex has tournament outdegree 35 and signed row sum seven;
every M vertex has outdegree 27 and signed row sum minus nine. With
root signs s_i=+1 on P and -1 on M, this is precisely

\[
\sum_j T_{ij}=8s_i-1.
\tag{4}
\]

Here is a compact globally odd realization. Start with the canonical
odd cube signs `c_i(x)=(-1)^(sum_(j<i)x_j)`. Define a vertex gauge g by

```
g(0)=1;
g(e_i)=s_i;
g(e_i+e_j)=-T_ij for i<j;
g(x)=1 whenever |x|>=3.
```

Set `sigma_i(x)=c_i(x)g(x)g(x+e_i)`. Gauge factors cancel on every
face, so the full 64-dimensional signing is odd. Its root signs are
s_i, and its away signs satisfy

\[
\sigma_j(e_i)=s_iT_{ij}\quad(i\ne j).
\]

Equation (4) gives signed degree eight at the root and every neighbor;
all these vertices therefore have positive degree 36.

In the root conflict link, U has exactly A as its retained neighbors.
Thus 19 missing directions have only 18 retained neighbors. Replacing
the old root star by J union U gives a legal 37-edge star, improving
the previous 36. This verifies that odd curvature, S^2=64I, and
regularity at the root and every neighbor do not suffice for star
optimality.

The signing is **not globally regular**. In the stated labeling
`A=0,...,17`, `J=18,...,35`, `U=36,...,54`, `C=55,...,63`, the vertex
`e_0+e_1` has signed degree -62 and positive degree one. This explicit
failure is part of the certificate, so the example cannot be mistaken
for a counterexample to the full global-regularity hypothesis.

## Verification and remaining question

`verify_regular_odd_links.py` verifies the Q4 base, every one of the
65,536 Q16 signed row sums, the exact star Gram matrix and all 63
nonempty missing-direction subsets at its root. It also verifies all
64 tournament row sums in the Q64 model, the root and neighbor signed
degrees, all 2016 root faces, the improving star, and the displayed
degree-one vertex. Global oddness in the latter is supplied by the
explicit gauge-cancellation proof, not by enumerating 2^64 vertices.

The general question whether every globally regular positive odd
signing has maximum-cardinality stars remains unresolved here for
n>=64. No counterexample satisfying that full hypothesis is claimed.
