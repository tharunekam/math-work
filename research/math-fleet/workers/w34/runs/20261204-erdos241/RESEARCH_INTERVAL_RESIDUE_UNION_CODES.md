# Re-encoding an arbitrary union of residue classes in a B3 set

Let f(N) be the maximal size of a B3 subset of {1,...,N}, with three summands and repetitions allowed. Put Lambda=limsup f(N)^3/N. Fix an integer Q>=1, a set R of d residues modulo Q, and an injection r -> c_r from R into a B3 subset of the cyclic group Z/uZ. For every B3 set A in {1,...,N}, write A_R={a in A : a mod Q lies in R}. Then

```
|A_R| <= f(u (floor(N/Q)+1)).                                  (1)
```

Take the standard representatives 0<=r<Q and 0<=c_r<u. Write each a uniquely as Qk+r with k=floor(a/Q). Map a to 1+uk+c_r. This value lies in {1,...,u(floor(N/Q)+1)}, and the map is injective because reduction modulo u recovers the residue label r and then the quotient k. Given equality of two three-term encoded sums, reduction modulo u and the cyclic B3 property force exactly the same multiset of three residue labels on each side. Hence the two integer code-address sums are equal. The original equality now forces equal sums of k, and the original integer sums of Qk+r agree. B3 of A gives equality of its two unordered triples; their encoded triples agree as well. This proves (1).

In particular, if N_j tends to infinity, m_j=|A_j|, m_j^3/N_j tends to lambda>0, and the normalized residue populations converge to probabilities p_r, then for every such R and cyclic code,

```
lambda Q (sum_{r in R} p_r)^3 <= Lambda u.                     (2)
```

Indeed the integer on the right side of (1) is asymptotic to u N_j/Q, and f(n)^3/n has upper limit Lambda along every subsequence. Even without the existence of the individual p_r, (1) bounds the limsup of |A_R|^3/N_j. The inequality applies independently to each R, so one may use the sum of the d largest residue probabilities on its left.

## Explicit small cyclic codes

Each row lists integer representatives for a cyclic B3 set. The last column counts distinct unordered sums with three summands, including repeats.

| d | u | addresses | distinct sums modulo u |
|---:|---:|:---|---:|
| 1 | 1 | 0 | 1 |
| 2 | 4 | 0,1 | 4 |
| 3 | 13 | 0,1,4 | 10 |
| 4 | 30 | 0,1,5,19 | 20 |

For the last row the residues are 0,1,2,3,5,6,7,8,9,10,11,13,15,19,20,21,24,25,27,29. The attached exact replay also verifies the first three rows. Only code validity is needed for (1). A code may leave some cyclic residues unused. In particular the d=4 row maps any four chosen input classes, however irregularly situated, into a length 30N/Q+O(1) interval. Applying the single-residue cap separately to those four only gives a cubed factor 64 for their total mass.

## Address patterns with additive relations

There is a more general sufficient condition for a chosen pattern. For each r in R choose an integer lift b_r congruent to r modulo Q and a distinct address c_r in {0,...,u-1}. For every two multisets T,T' of three residue labels whose integer c-sums agree modulo u, require

```
u (sum_T b_r - sum_T' b_r) = Q (sum_T c_r - sum_T' c_r).       (3)
```

The map a -> u(a-b_r)/Q+c_r then carries A_R injectively to a B3 set: in an equality of encoded triple sums multiply by Q, use (3), and recover u times the original triple-sum equality. The lifts can shift each of the finitely many residue classes by a fixed constant, so all outputs lie in a translate of an interval of length uN/Q+O_{Q,R,u,b,c}(1). The limiting bound (2) follows. For (1) with a cyclic B3 code the two triples have identical residue multisets, so (3) holds for the standard lifts. For a coset of a subgroup of order v of Z/QZ one can simply divide the corresponding common modulus Q/v and use the smaller factor v. Consecutive lifted addresses in a cyclic arithmetic progression also allow the small-base re-encoding in the companion peak argument.

This is an unconditional finite inequality and a consequence for the original interval extremal function. It supplies upper bounds for concentrated residue profiles and leaves the value of Lambda open.
