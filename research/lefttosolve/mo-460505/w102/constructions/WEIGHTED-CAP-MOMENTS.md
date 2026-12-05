# Quadratic moments of the weighted short cap

Consider the rooted translation model on the vector space of dimension seven over the field with three elements. The 112 short projective directions form a cap. A short direction lying on exactly `m` vector hosts has integer weight `(m − 1) / 3`. Give every long direction weight zero. The total weight is 108. The weight of a projective hyperplane is 24 plus three times the number of vector hosts it contains. These are the incidence hypotheses used below. See [the original cap section argument](https://github.com/tharunekam/math-work/blob/b64214ec2bc8459016e98b38bdd3a4be5cb333ce/research/lefttosolve/mo-460505/w102/constructions/CAP-SECTIONS.md).

## Twenty-eight equations over the field with three elements

Choose either of the two nonzero vector representatives $v_p$ of each projective direction $p$. The symmetric matrix

$$G=\sum_p w(p)\,v_p v_p^{\mathsf T}$$

vanishes over $\mathbf F_3$. This condition is independent of the chosen representatives, since changing the sign leaves the matrix entrywise unchanged.

For each nonzero normal $a$, the hyperplane indicator at $v_p$ equals $1-(a^{\mathsf T}v_p)^2$ in $\mathbf F_3$. Both the total and the hyperplane weights are divisible by three. Subtracting them gives $a^{\mathsf T}Ga=0$. Evaluate on the seven unit vectors to obtain the diagonal entries. Evaluate on the 21 sums of distinct unit vectors to obtain twice each off-diagonal entry. Two is invertible in $\mathbf F_3$. Conversely, a zero Gram matrix and a total weight divisible by three force every hyperplane weight to be divisible by three.

The 28 monomials are $v_i v_j$ in order $0\leq i\leq j<7$, with $i$ increasing first, then $j$. An optional first coordinate of 1 enforces the total weight modulo three as a 29th equation.

## Testing an incomplete host family

Supply all 1,093 canonical direction labels, each with a forced residue in $\{0,1,2\}$ or with a free residue. Fix only residues that are forced in every completion. A known long direction has residue zero. If a known short direction currently lies on $m_0$ selected hosts, and at most $r$ further admissible hosts could contain it, each final weight obeys

$$\max(0,\lceil(m_0-1)/3\rceil)\leq w\leq\min(12,\lfloor(m_0+r-1)/3\rfloor).$$

For the upper bound of 12, the vector hosts through a fixed short direction contain three further short directions each. Two distinct vector hosts through the same direction share no other direction. These triples of further short directions are disjoint subsets of the other 111 points of the cap, so $m\leq37$. Every count of future hosts used for $r$ must cover all possible native and nonnative hosts. An incomplete catalogue can safely leave the coordinate free.

Write $c_p$ for the column of quadratic monomials, optionally preceded by 1. The free columns must span the target $-\sum_{p\text{ fixed}}w(p)c_p$. Gaussian elimination tests this condition. An obstruction supplies coefficients of a polynomial $Q$, homogeneous quadratic or quadratic plus a constant. Every free direction must satisfy $Q(v_p)=0$ while the sum of the prescribed weights times $Q(v_p)$ is nonzero. Both checks use only the published columns and residues. This remains a valid rejection if free residues were allowed too liberally. A feasible linear system leaves the original integer, cap and incidence requirements open.

## Exact thresholds for skipping the linear test

With at least **608 free directions**, the 28 quadratic columns necessarily have full row rank. With at least **730 free directions**, the 29 columns including the constant coordinate necessarily have full row rank. Rank here is the matrix rank of the columns of all free points. Above each threshold, every right hand side passes the corresponding unrestricted residue problem.

To verify the thresholds, a rank defect would give a nonzero polynomial vanishing on every free point. In odd characteristic each homogeneous quadratic is diagonalizable. Indeed, if the form is nonzero, there is a vector with nonzero quadratic value, since polarization would otherwise make its bilinear form zero. Splitting off that vector and its orthogonal complement gives diagonalization by induction, including degenerate forms. Over $\mathbf F_3$, diagonal coefficients are 0, 1, or 2. If a quadratic currently takes a residue $t$ on $N_t$ assignments, appending a coordinate with coefficient $a$ changes the counts to $N'_t=N_t+2N_{t-a}$. There is one zero coordinate and two coordinates with square 1.

Exhausting the 35 choices of positive and negative diagonal ranks with nonzero total rank at most seven yields maximum projective level sizes **607, 729, 729** for values 0, 1, 2. For level zero, omit the zero vector before dividing by two. For either nonzero level, division by two directly identifies the projective representatives. A nonzero constant polynomial alone has no zeros. These counts bound the free set for any possible separating polynomial.

The two thresholds are sharp. The free locus $x_0x_1=0$ has 607 points and rank 27 in the homogeneous system. Prescribing weight one at $[1,1,0,0,0,0,0]$ and zero elsewhere outside that locus produces an obstruction. The free locus $x_0^2=1$ has 729 points and homogeneous rank 28. Prescribing weight one at $[0,1,0,0,0,0,0]$ and zero elsewhere outside it obstructs the augmented system via $x_0^2-1$.

## Reproduction

The self-test verifies the diagonal histograms and both sharp boundary cases. Each obstruction explicitly reevaluates the returned polynomial on every free direction and recomputes the weighted sum on the fixed directions.

```sh
node research/lefttosolve/mo-460505/w102/constructions/weighted-cap-moments.mjs --self-test
```

For a partial case, pass `--rows rows.json`. The file contains all 1,093 pairs `[direction, residue]`, using JSON `null` for a free residue. Canonical labels choose the smaller base-three integer among a vector and its coordinatewise negative. The catalogue check accepts `--catalogue signed-input-39.json`. Using only the 108 long axes fixed by the 36 base orbits of specimen 323 leaves 985 free directions. Their homogeneous and augmented ranks are 28 and 29. This particular relaxation yields no initial exclusion.
