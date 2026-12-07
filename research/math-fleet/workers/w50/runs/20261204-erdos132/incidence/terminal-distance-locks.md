# Terminal distances and four-site certificates

Let A be a finite set of n sites in the Euclidean plane. Let J be its set of positive distances, and let T consist of the distances d in J for which 2d is absent from J. A radius is certified when one original site has three distinct neighbors at that radius whose three displacement vectors are pairwise nonparallel.

If R counts the rare positive distances and C counts the certified radii, then

```
n ≤ 8 (R + C + 1)².
```

Consequently, in any sequence with bounded R and unbounded n, the number of different certified radii tends to infinity. At each one, four of the original sites force any affine map preserving those three equal lengths to have orthogonal columns of equal norm.

## An annulus contains at most |T| + 1 distances

Starting from any d in J, repeatedly double so long as the next value is in J. This terminates because J is finite and d is strictly positive. Two different starting values that reach the same terminal value differ by an integral power of two. In a half-open interval (s,2s] with s positive no two different values have that property. Therefore the interval contains at most |T| realized distances. Adding its lower endpoint increases the bound by at most one.

## Two diameter arguments

Write K = |T| + 1. Every closed multiplicative annulus [s,2s] contains at most K realized lengths. For a set of at least two sites, choose endpoints a,b of its diameter D. Every site is at distance at least D/2 from a or b by the triangle inequality. All sites therefore lie on a union of at most 2K positive-radius circles, centered at a or b.

Fix one such circle H and put S = A ∩ H. If S has at least two sites, take diameter endpoints p,q of S and write D′ for their separation. The same covering argument gives at most 2K circles centered at p or q with radii in [D′/2,D′] whose union contains S. Because p and q lie on the positive-radius circle H, neither equals its center. Each of the new circles meets H in at most two sites. Thus |S| ≤ 4K, which also holds for an empty or singleton S. The original covering gives n ≤ 8K². The assertion holds directly when n ≤ 1.

## Every frequent terminal radius certifies four sites

For a realized distance d with more than n unordered occurrences, its distance graph has average degree larger than two. A site o has three distinct neighbors a,b,c at distance d. If two of the three displacement vectors at o are parallel, equal norm and distinct endpoints make them antipodal. Their endpoints would be at distance 2d. This is impossible when d is terminal. Hence every terminal radius is rare or certified, giving |T| ≤ R + C.

For vectors u,v,w of equal nonzero Euclidean norm, let φ(x,y) = (x²,xy). The exact identity

```
‖u‖² det(φ(v)−φ(u), φ(w)−φ(u)) = det(u,v) det(u,w) det(v,w)
```

proves that any three different unoriented vectors at one radius produce two independent equal-length comparison rows. A quadratic form preserving the comparisons has zero mixed coefficient and equal diagonal coefficients. Applied to the Gram matrix of an affine map, this proves the stated certificate. The polynomial identity is in finite/CircleComparisonDet.lean. The equal-radius geometric adapter is in incidence/AffineLockingSix.lean. This note proves the complete counting and certification statement in ordinary mathematics; the determinant factorization has passed the native checker and the remaining finite and geometric implications are being verified.
