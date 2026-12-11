# Leave-degree range rigidity and two-degree variance budget

W9061569 G23. Extends the existing regular-leave theorem to irregular leaves of narrow range. The centered adjacency estimate and negative-affine residual identity are the earlier W18 and regular_leave_regularity.md baseline, respectively. The range, minimal gap and two-class variance deductions below are the contribution here. No canonical root proof or priority claim.

Let G be a simple C4-free graph on N vertices, with adjacency A, degree vector g, mean mu, minimum delta >= 2, maximum Delta. Let ell be the leave-degree vector, r=max ell-min ell, M=max ell, t=delta-1, and K=Delta-1+M. If G is nonregular let h be the smallest positive difference between its distinct original degrees (a positive integer).

The square identity A^2=diag(g-1)+J-L and row identity Ag=(N-1)1+g-ell give, for u=g-mu1 and orthogonal projection Q onto 1-perp,

    e=(ell-mean(ell)1)+(mu-1)u=-QAu,
    ||e||^2 <= K ||u||^2.

Indeed ||Au||^2=sum (g_i-1)u_i^2-u^T L u <= K||u||^2 by 2|u_i u_j|<=u_i^2+u_j^2. For any centered vector z, sum_{i<j}(z_i-z_j)^2=N||z||^2. Therefore

    sum_{i<j} [ell_i-ell_j+(mu-1)(g_i-g_j)]^2
        <= K sum_{i<j}(g_i-g_j)^2.                    (1)

## Range theorem, without assuming the leave regular

If (mu-1)h>=r, orient each unequal-degree pair so d=g_i-g_j>=h. Then
    ell_i-ell_j+(mu-1)d >= (mu-1)d-r >= (mu-1-r/h)d >= 0.
Squaring, summing and dividing by the positive degree-pair energy in (1) proves
    ((mu-1)h-r)^2 <= K h^2.                           (2)

In particular every nonregular witness has
    r >= h(mu-1-sqrt(K)).
If r>=h(mu-1) the conclusion is immediate; otherwise it follows from (2).

There is a convenient order-only strengthening when r<=th. Put s=N-1-M, the minimum two-step row count. The local neighbor-degree identity gives s>=t(t+1) and t Delta<=s+r. Thus
    t K <= t(N-1)-t^3+r.
Since mu>delta, (t h-r)^2<((mu-1)h-r)^2 when r<=th. Combining yields the strict necessary condition

    t h^2 (N-1-t^2)+r h^2 > t(th-r)^2.                 (3)

For r=0 this recovers the inherited N-1>2t^2. For every fixed C, if delta>=sqrt(N)-C, the row bound Delta<= (N-1)/(delta-1) and M<=N-1-delta(delta-1) give K=O_C(delta). Thus every nonregular graph in this band must have r/h >= delta-O_C(sqrt(delta)). In particular all leaves of range o(delta), and even range <=(1-epsilon)delta for any fixed positive epsilon, force regularity for sufficiently large delta. This covers irregular leaves, not just regular ones. It does not assert that all remaining regular graphs are impossible.

## Pair ordering and exact two-degree variance ledger

Let W=sum_{i<j}(g_i-g_j)^2. Every pair with distinct degrees and (g_i-g_j)(ell_i-ell_j)>=0 contributes at least (mu-1)^2(g_i-g_j)^2 to the left of (1). Their degree-difference squared weight is at most K W/(mu-1)^2. In the near-Ramsey band this is O_C(1/delta) of W.

In the two-degree case let the lower and upper classes have sizes a,b, degrees d,d+h, leave means l0,l1 and population variances V0,V1. Splitting (1) into same-class and cross-class unordered pairs gives the exact identity for its left side divided by ab:

    (l0-l1-h(mu-1))^2 + (N/b)V0 + (N/a)V1 <= K h^2.  (4)

The cross-pair average is the squared mean difference plus V0+V1; same-class sums are a^2 V0 and b^2 V1. The right side is K h^2 because W=ab h^2. This includes arbitrary relative class sizes, even a minority of bounded size. For any 0<=theta<1, the fraction of cross pairs with ell_low-ell_high <=theta h(mu-1) is at most K/[(1-theta)^2(mu-1)^2]. For a minority b=o(delta) and fixed h, the low-class population variance is o(1). The large degree class then has one leave value on a 1-o(1) fraction of its vertices (integer pair differences give 1-max frequency <=2V0).

## Controls and limits

An exact Python audit executed twice byte-identically on all 194 nonempty C4-free graphs in the NetworkX atlas (orders <=7); 12 were nonregular with minimum degree >=2, 8 exercised (3), 11 exercised (4), and 11 had nonzero misordered weight. Eight actual projective polarity graphs over prime fields q=2,3,5,7,11,13,17,19 were checked with integer arithmetic, obtaining N=q^2+q+1, delta=q, Delta=q+1, h=1 and leave range r=q. This shows the leading coefficient 1 in the near-Ramsey necessary range cannot be improved on the full band delta>=sqrt(N)-C (e.g. C=1). These are not counterexamples to the exact fixed-offset Ramsey claim. The standard projective construction normalizes a nonzero vector by its first nonzero coordinate, joins distinct points orthogonal under the ordinary dot product, and deletes loops. Distinct points have exactly one common orthogonal projective point before loop deletion; hence no C4. The absolute points have degree q and leave degree q; nonabsolute points have degree q+1 and leave degrees at most two, with a zero-leave nonabsolute point for these controls.

Audit source SHA256 dfe9f2ed815777a448ac078b2385823b46548f9d8aaa51ab8ab0f707835646b8; JSON SHA256 7d581fe73d6a21edd3273ed24356d2dd626e54f23e8b0f98ac0e7bc6470d428e. Local execution command: python erdos552_leave_range_audit.py | cmp - erdos552_leave_range_audit.json. Source and full results are conversation attachments unless separately archived.

No full graph-level Lean proof; scalar lemmas are separate auxiliary work. No universal forbidden orders, no claim of comprehensive novelty, no duplicate publication.
