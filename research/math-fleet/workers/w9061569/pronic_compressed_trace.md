# Compressed nonnegative trace, signed residual counts, and nonsaturation

## Statement

For actual simple C4-free graphs of minimum degree at least d at d=h(h+1), N=d²+d/2+eta (eta=0 or 1), distinguish the four nonprincipal integral roots h,-h-1,h+a,-h+a-1, a=2 or 3. Let r count every other nonprincipal adjacency eigenvalue with multiplicity. Along bounded-r sequences, write x_j for subsequential limits of the normalized exceptional closed-leave eigenvalues (d-mu_j²)/d. Then

    -3/2 <= x_j <= 1,     sum_j x_j >= -3/2.                   (1)

The second inequality is new here and does not assume that exceptional eigenvectors are delocalized. Combining it with the previous irregular quartic diagonal residue law gives the following eventual bounds for a=3:

    d/2+eta mod 8          0   1   5   6   7
    necessary r           5   6   3   4   4

In particular the residue-one trace-five family has at least six exceptional eigenvalues, and the residue-zero family at least five. If residue zero has exactly five exceptional modes along a sequence, every subsequential limiting signed profile must have three strictly positive and two strictly negative modes (the latter have magnitude >1). For a=2 in residue zero mod 4, the still-surviving r=3 profiles have no zero limiting modes. If there is one positive mode z, it must satisfy z>97/100; if there are two positive modes, both squared magnitudes are >=1/2. These are necessary conditions, not claims of existence.

The proof also gives a general quantitative nonnegative-matrix trace truncation lemma and a uniform negative-diagonal estimate, independent of the graph application. The Ramsey root remains open; these bounds are not unrestricted forbidden orders.

## 1. Localization-free finite-rank compression

Let M be an n-by-n real symmetric entrywise nonnegative matrix. Suppose M=K+T, where K=sum_{j=1}^k theta_j v_j v_j^T for orthonormal real vectors v_j, with |theta_j|<=B and ||T||op<=epsilon. (K need not be a spectral truncation of M for this lemma.) Fix 0<delta<1. For each coordinate vector v_j partition the n indices by signed multiplicative intervals with lower endpoints

    delta/sqrt(n), (1+delta) delta/sqrt(n), ...

up to 1, and one interval for |v_j(i)|<delta/sqrt(n). Intersect the k partitions, discarding empty cells. There are at most

    m=(1+2[1+ceil(log(sqrt(n)/delta)/log(1+delta))])^k

cells. Approximate v_j on each cell by its signed lower endpoint, or zero on the small interval. The squared Euclidean error is at most delta² on the small entries (each squared error <=delta²/n), and at most delta² sum_i v_j(i)²<=delta² on the other entries. Therefore the total squared error is <=2delta². This argument uses relative bins and does not require a uniform bound on sqrt(n)*v_j(i).

Let S be ANY subset of the indices. Intersect the cells with S and let P_S be the orthogonal projection onto the span of their normalized indicator vectors (zero outside S). For each j,

    0 <= ||1_S v_j||² - ||P_S v_j||² <= 2delta².

The last inequality follows by comparison with the above piecewise constant approximation restricted to S. Every normalized indicator is entrywise nonnegative, so tr(P_S M)>=0. Also |tr(P_S T)|<=epsilon*rank(P_S)<=epsilon*m, by summing the Rayleigh quotients on the orthonormal indicator basis. Thus

    0 <= tr(P_S M)
      <= sum_{i in S} K_ii + 2 B k delta² + epsilon*m.

This proves simultaneously for every S,

    sum_{i in S} K_ii >= -2 B k delta² - epsilon*m.             (2)

Taking S all indices yields the trace bound; taking S={i:K_ii<0} yields sum_i max(0,-K_ii)<=2Bk delta²+epsilon*m. If k is bounded, B=O(1) and epsilon=O(n^-gamma) for a fixed gamma>0, first take n->infinity at fixed delta, then delta->0. Both the negative trace and total negative diagonal part are o(1). Even k=o(log n/log log n) is allowed: take delta=1/(k+log log n) for sufficiently large n. Then k*delta²=o(1), log m=O(k log log n)=o(log n), so epsilon*m=o(1). The conclusion is not obtained by naively taking tr(T), which could be large.

## 2. Application to actual closed leaves

As in pronic_irregular_rank_two.md, all vertex degrees are d or d+1 for large d. Let u_i=deg(i)-d, alpha=mean u, Q=J+dI-A², and s=N+d-d². Q is entrywise nonnegative, with row sums s-d*u_i-(Au)_i<=s. The previous bounded-r degree/Perron and quartic diagonal results give alpha=O(d^-3/2), hence alpha->0. Only alpha->0 is needed in the trace compression step.

For completeness, a weaker alpha=O((r+4)/d) already follows from the exact signed quartic residual K in that note: rank K<=r+4, norm O(d²), and its diagonal is <=-d/2+O(1) on every high-degree vertex. Comparing the sum of the absolute diagonal entries with the nuclear norm bounds the high-degree count by O((r+4)d). Thus the trace inequality below also applies with r=o(log d/log log d), even without invoking the second-order Perron expansion.

By min-max on the mean-zero subspace using A²=J+dI-Q and ||Q||<=s, every nonprincipal adjacency eigenvalue mu has |mu|<=sqrt(d+s). There is a unique absolute principal adjacency mode lambda>=d for large d. Let E be its rank-one orthogonal projector, e=1/sqrt(N) times the all-ones vector. Since ||(A-dI)e||²=alpha, the projection of e onto the nonprincipal space has norm O(sqrt(alpha)/d). The principal coefficient in this same norm estimate gives lambda=d+o(1). Hence

    Q_* = dI-A²+NE,
    rank(Q-Q_*)<=2,  ||Q-Q_*||=O(d sqrt(alpha))=o(d).

Q_*/d is symmetric, with principal eigenvalue tending to 3/2, exceptional eigenvalues g_j/d=(d-mu_j²)/d in [-s/d,1], and every other eigenvalue O(d^-1/2) from the four fixed distinguished roots.

Use the indicator compression in (2) with the principal and r exceptional modes of Q_*/d. Rather than paying the rank-two error times the cell count, note that |tr(P_S(Q-Q_*)/d)|<=2||Q-Q_*||/d=o(1) for every orthogonal projection P_S. This follows from the nuclear norm of the rank-two difference. The remaining spectral tail of Q_*/d has norm O(d^-1/2), so the same relative-bin proof gives, uniformly for S,

    sum_{i in S} ([(N+d-lambda²)/d] E + sum_j (g_j/d) v_j v_j^T)_ii >= -o(1).

In particular, on bounded-r convergent subsequences, the total trace yields (1). The uniform negative-diagonal version is stronger than (1) and remains valid even for concentrated exceptional eigenvectors. It also applies to arbitrary near-band graphs whose nonprincipal normalized Q spectrum admits such a small-rank truncation with polynomially small tail.

## 3. Signed square budgets and the new residue bounds

Write p,n for the number of positive and negative limiting x_j, and S=sum_j x_j². Zero limits are omitted from p,n. With positive magnitudes z_i<=1 and negative magnitudes y_i<=3/2, (1) says sum y_i<=3/2+sum z_i. Since z_i²<=z_i and y_i²<=(3/2)y_i, we obtain two independent caps:

    S <= 9/4+(5/2)p,
    S <= p+(9/4)n.                                           (3)

The previous irregular diagonal residue law (equation (4) of pronic_irregular_rank_two.md) gives S>=L_a, where L_a is the least strictly positive representative of d/2+eta-a²-1/4 modulo 4(a-1).

If r<=4, split p<=1 and p>=2 in (3); the first case gives S<=19/4, and the second gives S<=13/2 using p+n<=4. If r<=5, split p<=2 and p>=3; the first gives S<=29/4 and the second S<=15/2. For r<=2 the cap is 13/4. For r<=3, p=0 gives S<=9/4 and p>=2 gives S<=17/4. For p=1, the two possible negative magnitudes x,y (zero padded) have x+y<=5/2, and x,y<=3/2, so x²+y²<=13/4: if either is <=1 this is immediate, and otherwise use x²<=(5/2)x-3/2 and the same for y. Adding the positive square gives S<=17/4. The rank-1 cap is 9/4.

Thus the sharp continuous scalar caps (before other graph restrictions) for r=1,2,3,4,5 are respectively 9/4,13/4,17/4,13/2,15/2; they are achieved by spectra in the interval satisfying (1), not necessarily by graphs. For a=3 the residue lower bounds for residues 0 through 7 are 27/4,31/4,3/4,7/4,11/4,15/4,19/4,23/4. Comparing proves the claimed improved rank bounds. In particular residue zero excludes r<=4 even though the old trace cap 9r/4 did not; residue one excludes r<=5. The earlier rank-one result applies additionally at all residues.

## 4. At most one saturated negative mode

This separate argument works for arbitrary near-band C4-free graphs with alpha->0, not only the four-root family. On Q_*/d, the principal limit is 3/2 and all other eigenvalues are <=1. Since ||Q-Q_*||/d=o(1) and E-ee^T=o(1) in operator norm, every unit vector f satisfies

    f^T (Q/d) f <= 1+(1/2)(f^T e)^2+o(1)

uniformly in f. If v is a unit vector with v^T(Q/d)v->-3/2, entrywise nonnegativity gives |v|^T(Q/d)|v|>=-v^T(Q/d)v->3/2. Thus || |v|-e ||=o(1). In particular v is o(1) in Euclidean norm from the vector obtained by giving each coordinate its sign times 1/sqrt(N) (either sign at zero).

Suppose two orthonormal vectors v,w span a subspace whose normalized Q Rayleigh quotients tend uniformly to -3/2 (for instance two exceptional eigenvectors with g_j/d->-3/2). Then v,w,(v+w)/sqrt(2) all have absolute values o(1) from e. Replace v,w by their signed uniform vectors; the absolute value of their normalized sum is still o(1) from e by the triangle inequality. But every coordinate of this last absolute value is either 0 or sqrt(2)/sqrt(N), so its distance from e is at least sqrt(2)-1. Contradiction. At most one limiting normalized exceptional mode can therefore equal -3/2.

For a=3, residue zero and r=5, S>=27/4. Equations (3) exclude p<=1 and p>=4. If p=2, n<=3, sum of negative magnitudes <=7/2. The maximum of their squared sum is 19/4, attained only at (3/2,3/2,1/2) up to permutation. To see this, zero-pad to three coordinates; moving mass from a smaller interior coordinate to a larger one until one reaches 0 or 3/2 strictly increases squared mass. At maximum there is at most one interior coordinate; the full 7/2 mass budget must be used. This proves the maximum and its uniqueness. Adding the two positive squares (<=2) gives S<=27/4, and equality would force two saturated negative modes, just excluded. Hence p=3 and n=2 (if n<=1 the second cap in (3) is too small). The two negative squared magnitudes total at least 15/4, so each is >=3/2 and each negative magnitude exceeds 1. This is a new restriction on the remaining rank-five profiles.

## 5. Shift-two rank-three survivors

For a=2, residue zero mod4, S>=15/4. The r<=2 cap 13/4 rules out zero limiting modes in r=3. All-positive and all-negative are excluded by (3). With two positive modes, each square is >=1/2 (subtract the other positive square <=1 and the negative square <=9/4 from S).

With exactly one positive mode z and two negative magnitudes x,y, the previous exact cubic trace ledger (pronic_irregular_rank_two.md Section 4) gives x³+y³<=z³+19/8. From (x-6/5)²(x+3/5)>=0 we have x³>=(9/5)x²-108/125, and likewise for y. Hence

    (9/5)(15/4-z²)-216/125 <= z³+19/8.

If 0<=z<=97/100 the left minus right is at least 40707/1000000>0, a contradiction. This proves z>97/100. Equivalently the corresponding exceptional adjacency eigenvalue has limiting squared magnitude divided by d less than 3/100. No exclusion of these final rank-three shift-two profiles is claimed.

## Verification scope

The graph-level proof uses the preceding balanced-shift diagonal and cubic ledgers, the new relative-bin projection estimate, actual nonnegative Q, and an absolute-value saturation argument. The Lean module checks the finite scalar trace and sign budgets, not the full spectral partition construction or limiting graph theorem. The exact Python audit checks genuine C4-free small graphs, exact rational eigenspaces when integral, block trace ledgers, synthetic nonnegative localization/strict projection-loss controls, and finite scalar budgets. Synthetic spectra and matrices are not large Ramsey witnesses. External novelty is not claimed. The canonical prize proof is not complete.
