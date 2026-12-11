# Exact physical common binary/ternary bases through rank twenty-eight

Independent supporting extension of RANK-TWENTY-SEVEN.md at 51a2bd2dd1ba0d3f296facc57fa204f1a9966da8. Retain integral exactness im D = ker A, transfer N = A_U D_U and the earlier physical small-minor and modular-rank bounds. This is not stock Lean acceptance, an integral unit-basis theorem, an original solution or a principal lease claim.

## Recursive nonedge bound

Let B be any nonsingular w-square of N. Upper-face labels have size q+2, lower-face labels size q; upper labels are adjacent when their intersection has size q+1. The clique classification and outside-neighbor bound of RANK-TWENTY-SEVEN.md apply to every induced subgraph: any clique of at least three labels is a star or top, and if it is maximum each outside label is adjacent to at most two of its members. Indeed, no outside label can belong to the same full star or top (else the clique could be enlarged).

For n labels with clique number at most k, define h(n,k)=0 for n<=2; for k<=2 use the Mantel nonedge bound binom(n,2)-floor(n^2/4). Truncate k at n. For k>=3 take the minimum of the triangle-free bound and (n-j)(j-2)+h(n-j,j) over 3<=j<=k. If actual clique number is j>=3, choose a maximum clique of size j and count missing cross edges and the nonedges in the remaining induced graph, which has clique number at most j. Induction proves h is a lower bound. For actual maximum clique k>=3 there are thus at least H=(w-k)(k-2)+h(w-k,k) nonedges; for clique number <=2 use h(w,2).

Each nonedge yields two ordered column-support overlaps <=1. In the rank-27 Gram argument replace K=2(w-3) by K=2H. With T nonzero entries, M=w(w-1), P=T^2/w-T, the same Cauchy-Schwarz bound gives S=T^2/w+P^2/M when P<=M, and S=T^2/w+K+(P-K)^2/(M-K) otherwise. Here K<M for the enumerated lower bounds. A feasible Gram matrix requires S<=T^2, so discard impossible T with S>T^2. Apply the earlier eigenvalue-product bound, replacing the square root by its lower rational truncation at six decimal places; maximize over integer T from w through w^2. Call the bound G(w,H).

## Laplace bound for a large clique

Fix k>=3 and a maximum clique of k columns of B. Put m=max(b,c), the intrinsic cut ranks of RANK-TWENTY-SIX.md. Every k-square on these columns is singular or obeys the clique-star or clique-top determinant estimate from RANK-TWENTY-SEVEN.md: the upper labels remain a clique regardless of the chosen k rows. For a star, at most m active rows are contained in its shared middle face, by the actual opposite-part coordinate-unit projection; the others have support at most one on these k columns. Expanding along singleton rows leaves a square of size <=min(k,m). For a top each row has support at most three. Therefore each k-minor has squared magnitude <=max(g(min(k,m)),3^k), where g(s)=(s+1)^(s+1)/4^s and g(0)=1. Each complementary (w-k)-minor still has unit entry and two-minor bounds, hence squared magnitude <=g(w-k). Laplace expansion has binom(w,k) terms, giving by the triangle inequality
    det(B)^2 <= binom(w,k)^2 max(g(min(k,m)),3^k) g(w-k).
Take the minimum of this and G(w,H) for each k>=3, and the maximum over k and the triangle-free bound. No assertion about common signs of Laplace terms is needed.

## Exact cut enumeration

Keep the cut conditions and modular recurrence of RANK-TWENTY-SIX.md. Replace only the geometric upper bound. The exact rational replay excludes all failed cuts for r<=28. The four previously surviving rank-28 tuples require squared determinants 2888816545234944, 142657607172096, 1283918464548864, 11555266180939776 respectively. The new geometric upper bounds for w=19,20,21 and m=14 are strictly below 90385888232324, 1179495242362056, 11542297939877245 respectively. The critical w=21,k=18 Laplace bound is 193647625673675537109375/16777216, strictly below 11555266180939776. Rank-29 necessary survivors are (28,23,22,8,13,14,14), (28,24,23,9,13,14,14), and (29,21,21,7,13,15,13), not constructed examples.

Finite two-matroid intersection gives a common binary and ternary physical basis through rank 28. Integral middle exactness is essential. This does not imply a unit integral determinant or contradict the historical rank-twelve witness. Reproduce using python3 check_rank28.py; local exact rational replay exited 0. No Lean compilation or stock verdict is claimed.
