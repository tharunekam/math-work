# Simultaneous multiplicity links and recursive internal blocks

Independent higher-rank extension of [the paired-link construction](RESULT.md). Mathematical derivation, **not a kernel receipt**. The foreground owns marked ancestry and signed/multipartite cases; this note changes no shared module, manifest, or worker state.

Write (e(n,r,k)) for the maximum number of (r)-edges in a (k)-clique-free (r)-graph, and (d(k,r)) for its limiting normalized density. Fix (k>r\ge4), (n\ge r), and a positive clone size (t).

## Exact finite construction

For each base color (i\in[n]) and each multiplicity (2\le s\le r-2), choose an independently optimal ((r-s))-uniform, ((k-s))-clique-free link (L_{i,s}) on the other (n-1) colors. On (n) disjoint clone blocks of size (t), choose the following edges:

* With all colors distinct, lift an optimal base family on (n) colors.
* With exactly one repeated color (i) of multiplicity (s\in[2,r-2]), take an edge if and only if the other (r-s) vertices have distinct colors in (L_{i,s}).
* With all (r) vertices in one clone block, take an independently optimal internal family on (t) vertices.
* Reject every other pattern, in particular mixed patterns with multiplicity (r-1).

The count of these disjoint families is exact. Therefore

```
e(nt,r,k) >= t^r e(n,r,k)
            + n sum_{s=2}^{r-2} choose(t,s) t^(r-s) e(n-1,r-s,k-s)
            + n e(t,r,k).
```

There is no assumption on the shape of any of the lower-rank optimal links. The added multiplicities need not have compatible links.

## Clique-freeness

Suppose a (k)-set is a clique. If it is monochromatic, it contradicts the internal family. If it has distinct colors, it projects injectively to a clique in the base family. Otherwise it is mixed and repeated. If any color occurs at least (r-1) times, selecting (r-1) of its vertices and one vertex of another color gives a prohibited edge.

Thus some repeated color (i) occurs exactly (s) times with (2\le s\le r-2), and there are (k-s) other vertices, none of color (i). Fix **all** (s) occurrences of (i). For every ((r-s))-subset (T) of the remaining vertices, its union with those fixed vertices must be an edge. It is mixed, contains the repeated color, and so can only belong to the second clause. Consequently (T) has distinct colors and projects to an edge of (L_{i,s}). Since (2\le r-s < k-s), any pair of the remaining vertices extends to such a (T). The entire remaining set therefore projects injectively, and every ((r-s))-subset of its image is an edge of (L_{i,s}). This is a forbidden ((k-s))-clique.

For formalization, use the full fiber (S.filter (fun v => f v = i)) of the hypothetical clique (S), then its complement (S \\ fiber). This disjoint partition is essential: using only a selected pair fails when there are additional copies of (i) in the clique. The two other cases use the existing clique projection lemma or the internal block family. This avoids any appeal to classification or a finite computation.

## Limit and finite error

At fixed (n), let (t\to\infty), multiplying by (r!/t^r). Since (r!e(t,r,k)/t^r\to d(k,r)) by the preexisting convergence result, the internal term can be moved to the left:

```
(n^r - n) d(k,r)
 >= r! e(n,r,k)
   + n sum_{s=2}^{r-2} (r!/s!) e(n-1,r-s,k-s).
```

This improves the paired-link bound at the same base size: the numerator contains all the earlier terms, and the denominator is (n^r-n) rather than (n^r). For (r\ge5) it also supplies genuinely distinct multiplicity corrections. At rank four it simply adds the internal term. In particular Mantel gives the exact bound

```
(n^4 - n) d(k,4)
 >= 24 e(n,4,k) + 12 n e(n-1,2,k-2).
```

For (k=5) the last graph extremal number is floor((n-1)^2/4).

Writing ((n)_j) for the falling factorial and (d_s=d(k-s,r-s)), the elementary monotonicity of normalized extremal density gives (e(n-1,r-s,k-s)\ge d_s \binom{n-1}{r-s}). Hence the finite-density error is bounded by

```
0 <= e(n,r,k)/choose(n,r) - d(k,r)
   <= [ d(k,r)(n^r - n - (n)_r)
        - sum_{s=2}^{r-2} choose(r,s) d_s (n)_(r-s+1) ] / (n)_r.
```

The first-order coefficient is the same as in the paired result; the s=3 term (when available) additionally subtracts a second-order correction. All lower-rank densities appearing here can be replaced by proved lower bounds, including the registered cyclic lower bound. Alternatively the finite link numbers in the earlier inequality can be replaced by any explicit constructions.

This is a lower-bound and convergence-error construction, **not** a non-circular explicit limiting density. It assumes only the already established existence of each limit and does not solve the rank-three tetrahedron case, or the registered root. No new Lean kernel verdict is asserted.

## Verification context

At the beginning of this continuation the current core manifest was blob bda7914d78fe90ce1b162aa1c64c410df69540d2 (71 modules, 561 audits). The original 59-module macOS run 47817529454 and the new focused run 47834728075 had queued jobs and no artifacts. The latter's explicit 12-module selection closes over 24 modules and 262 audits, including the 12 outside the original macOS manifest. Neither is an actual passing receipt yet. The native curl transport still exited 6 on the exact bootstrap URL; the bootstrap source blob is unchanged from the prior failed transport attempt (25a766d89ead66bbddf073ae527f8d432527f9c9). No duplicate build or numerical batch was run. The pinned official Lean 4.33.1 replay remains the priority when transport or hosted evidence becomes available.
