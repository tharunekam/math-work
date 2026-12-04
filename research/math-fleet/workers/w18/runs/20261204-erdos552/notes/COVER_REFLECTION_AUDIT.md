# Reflection covers: exact reductions and finite search

This is research evidence for w18 / `Erdos552.erdos_552.parts.ii`, not a
proof of the root. The arguments below are paper proofs. The finite searches
are reproducible exhaustive programs, not Lean-certified computations.
The previously verified Bridge and Sidon Lean modules remain unchanged.

## 1. Exact reflection subclass

Let G be an abelian group of order q. Choose symmetric off-diagonal labels
f_ij = f_ji in G. On vertices (i,x), put the perfect matching
`(i,x) ~ (j,f_ij-x)` between each pair of distinct fibers. Every vertex has
degree q-1 and there are q^2 vertices.

A four-cycle must project to four distinct fibers: two distinct vertices in
one fiber cannot share a neighbor in a second fiber, because that fiber-pair
relation is a matching. For four distinct indices a,b,c,d, the obstruction is
equality of two of the three opposite-edge sums

```
f_ab + f_cd,   f_ac + f_bd,   f_ad + f_bc.
```

Consequently C4-freeness is equivalent to either of the following:

* Those three sums are pairwise distinct for every four-set.
* For each i != j, the q-2 elements f_ik-f_jk, k != i,j, are distinct.

The two C++ programs use these different characterizations.

## 2. Exhaustive normalization over Z/q

Fiber translations change f_ij to f_ij+c_i+c_j, so every valid array can
first be put in the form f_0j=0. Adding the same h to all entries f_ij with
i,j>0 also preserves all constraints: each opposite-edge sum acquires h
if the four-set contains 0, and 2h otherwise. This remains true for even q;
it does not rely on division by 2 or claim that the transform is a fiber
translation.

Thus some entry in row 1 can be made zero. The q-2 entries in that row are
distinct, by the constraints containing fibers 0 and 1. Permuting indices
2,...,q-1 sorts them. It is therefore sufficient to enumerate every subset
of q-2 residues containing zero as this row, with increasing representatives.
Equivalently, enumerate its two omitted nonzero residues. There are exactly
binomial(q-1,2) patterns. All remaining entries are then searched over all
q possible labels, with no extra symmetry restriction or unproved pruning.

## 3. Independent exhaustive results

`cover_reflections_csp.cpp` uses four-set inequalities, bitmask domains,
minimum-domain variable selection, and propagation only when three of the
four variables in an inequality are assigned. `cover_reflections_direct.cpp`
uses fixed edge order and incremental bitmasks of row differences. It has
no four-set constraints or domain propagation. Each program has explicit
time and node limits, and reports EXHAUSTED only if all patterns finish
without either limit being reached.

| q | Cyclic-reflection result | CSP nodes | Direct nodes | Patterns exhausted |
|---|---|---:|---:|---:|
| 4,5,6,7 | Witnesses | See receipt | See receipt | Not applicable |
| 8 | No witness in exhaustive search | 12,045 | 52,171 | 21 / 21 |
| 9 | Witness | 239 | 382 | Not applicable |
| 10 | No witness in exhaustive search | 1,908,942 | 9,722,196 | 36 / 36 |

For q=10 the two runs took 3.47291 and 4.91304 seconds respectively, below
their 50-second and 50-million-node limits. Both exited zero. The original
Python q10 run was interrupted and was UNKNOWN; these later completed runs
supersede that status. The original Python q8 search independently visited
the same 52,171 nodes as the direct C++ program.

The negative findings concern **only symmetric reflection matchings over
the cyclic groups Z/8 and Z/10**. They do not exclude arbitrary permutation
covers, reflection covers over a different group, or an eventual family
at all sufficiently large orders. In particular, the q=8 field construction
uses the additive group of F_8, which is not cyclic. A finite failure at q10
does not establish infinitely many failures.

Build and run commands:

```
g++ -std=c++20 -O3 -Wall -Wextra cover_reflections_csp.cpp -o cover_reflections_csp
g++ -std=c++20 -O3 -Wall -Wextra cover_reflections_direct.cpp -o cover_reflections_direct
./cover_reflections_csp 10 50 50000000
./cover_reflections_direct 10 50 50000000
```

Receipts: `cover_reflections_csp_controls.json`,
`cover_reflections_q10_csp.json`, and `cover_reflections_direct_results.json`.
They record exact source SHA256 values. The binaries are reproducible and
need not be committed.

## 4. Independent graph validation

`cover_reflections_validate.py` constructs the actual q^2-vertex graph,
checks every pair of distinct vertices for codegree at most one, verifies
degree q-1, counts triangles, and tests all possible reflection diagonal
completion constants derived below. Its saved receipt
`cover_reflections_validation_current.json` includes input and checker hashes.
It checked 15 witness outputs from the original Python search and both
C++ programs.

The original q9 witness has 81 vertices, 324 edges, degree 8, maximum
codegree 1, and 84 triangles. It has no reflection diagonal completion.
The new solvers find another q9 array, independently validated with the
same graph counts and the same absence of a diagonal completion.

## 5. Row sums and completion obstruction

Write r_i = sum_{k != i} f_ik, S = sum_{g in G} g. Let {u,v} be the two
elements omitted by row differences D_ij = {f_ik-f_jk : k != i,j}.
Then

```
sum D_ij = r_i-r_j,
u+v = S-r_i+r_j.
```

Filling diagonal entries d_i would add differences d_i-f_ij and f_ij-d_j.
Their sum gives

```
(d_i+r_i) - (d_j+r_j) = S.
```

For three distinct rows, adding the equations for (i,j) and (j,k), and
comparing with (i,k), forces S=0. Therefore cyclic even-order reflection
arrays can never have a full reflection diagonal completion, since
S=q/2 != 0. If S=0, every possible completion is d_i=K-r_i for one common
K. Only q candidates need checking. All saved small witnesses fail those
tests, including q5 and q7 where the ambient group is prime cyclic.

For a prime cyclic group, even arbitrary permutation diagonal completions
are forced to be reflections. The union of the two missing translations
is a single bipartite cycle of length 2q: their difference generates the
group. Its only perfect matchings are the two original translations.
Thus an added two-step permutation must equal one missing translation,
which forces its diagonal permutation to be a reflection. This concerns
completion preserving every existing fiber and off-diagonal matching;
it does not forbid an unrelated plane embedding.

## 6. Higher moments and character matrices

Over Z/q, put t_i=sum_{k != i} f_ik^2,
C_ij=sum_{k != i,j} f_ik*f_jk, and S2=sum_{g in Z/q} g^2. Then

```
u^2+v^2 = S2-t_i-t_j+2*f_ij^2+2*C_ij.
```

If 2 is invertible, the missing-pair discriminant is
`2*(u^2+v^2)-(u+v)^2=(u-v)^2`. For a prime field it is a nonzero square.
Over composite rings, distinct u,v can have (u-v)^2=0, so that stronger
conclusion must not be used.

For a nontrivial character chi of G, form M with zero diagonal and
M_ij=chi(f_ij). Its Gram matrix has diagonal q-1 and

```
(M M*)_ij = -chi(u)-chi(v).
```

Thus every off-diagonal magnitude is at most 2. For even cyclic q and the
parity character, M is real symmetric and M^2 has off-diagonal entries
in {-2,0,2}. If q is divisible by 4, entries between rows of opposite
row-sum parity vanish; if q=2 mod 4, entries between rows of equal
row-sum parity vanish. These are necessary near-conference identities,
not a proved nonexistence criterion. They do not currently explain the
q8 and q10 search outcomes by a general theorem.

## 7. Infinite family where fixed-fiber completion fails

The construction agent's characteristic-two family provides an unbounded
counterexample to any proposed automatic diagonal-completion theorem.
Let Q=2^a, q=Q-1, index the q fibers by i in F_Q^*, identify F_Q^* with
Z/q by a discrete logarithm, and set f_ij=log(i+j) for i != j.
For fixed i,j, the Mobius map (i+k)/(j+k) shows that the row differences
omit exactly {0,log(i/j)}, and the remaining q-2 differences are distinct.
Also r_i=-log i.

Suppose arbitrary permutation diagonal entries could complete these
two-step matchings. For every i choose j=i*gamma, where gamma is primitive.
The two missing translations then differ by a generator of Z/q. The
single-cycle argument forces the diagonal at i to be a reflection.
Hence every diagonal is a reflection. Since q is odd, S=0 and all
diagonals must be d_i=K+log i. With alpha=exp(K), pair (i,j) requires

```
alpha in {1+j/i, 1+i/j}.
```

For fixed alpha, this permits at most two ratios j/i, whereas there are
Q-2 possible nonzero ratios other than 1. For Q>=8, this is impossible.
Thus these covers have no fixed-fiber permutation-diagonal completion
for every q=2^a-1>=7. The family remains sparse and does not imply a
bounded-gap family of cover orders, so it does not settle the root.
