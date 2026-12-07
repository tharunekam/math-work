# A deterministic Fourier bound on every admissible addition after site deletion

Let F be an n-site B₃ set in the cyclic group G of order M, with all unordered three-sums distinct modulo M. Write r(x) for the number of ordered five-tuples a+b+c−u−v=x. Fix *any* frequency subset L. With the unnormalized transform f(t)=Σ_{a∈F}exp(2πita/M), put

    g(x) = (1/M) Σ_{t∈L} |f(t)|⁴ f(t) exp(−2πitx/M).

Let E_d consist of exterior x∈G minus F which are individually admissible in a B₃ extension after deleting at most d sites from F. The deleted sites may be chosen separately for each x. Then

    Σ_{x∈E_d} ( |g(x)|−24nd )_+²
      ≤ (1/M) Σ_{t∉L}|f(t)|¹⁰
      ≤ 6 n³ · max_{t∉L}|f(t)|⁴.                         (1)

When there are no omitted frequencies the right sides are zero. The same bound detects the stronger outer set of all x at which the five-sum equation has no surviving witness after the chosen deletions. It can be applied to any ordinary B₃ row F and candidate sites in [0,S]: choose M>3S, so that every modular three-sum comparison is an ordinary comparison. In particular this applies to arbitrary prefixes, without a chart or a pseudorandomness assumption. Its strength depends on the kernel g actually attained at prospective sites.

## Uniform incidence bound for five-tuples

For every x outside F and every marked site y∈F there are at most 24n ordered presentations containing y, including all possible repeats. For a specified positive role the remaining four sites have a fixed nonzero pair-difference t=x−y. Write them a+b−c−d=t and fix a. If b is outside {c,d}, then c+d−b=a−t is a proper signed two-plus/one-minus label. Such a label determines its negative site and its unordered positive pair by B₃, giving at most two assignments. If b equals a negative site, the other must be a−t. By B₂ there is at most one a such that both a and a−t are in F, and at this a there are at most 2n assignments with a common site. This gives at most 4n choices for a specified positive role of the mark. For a specified negative role of y, choose the other negative site. The remaining triple has at most six orderings. The three positive and two negative roles give 3·4n+2·6n=24n.

If x can be adjoined to a retained row, every one of its five-tuples must meet a deleted site. Otherwise x+u+v=a+b+c is an actual triple collision; x is outside F. Thus r(x)≤24nd even though the deletion choices may depend on x. Fourier inversion identifies r−g with precisely the omitted terms. The reverse triangle inequality gives the left side of (1) and Parseval gives its first upper bound. Finally (1/M)Σ |f|⁶≤6n³ because each ordered triple has at most six ordered permutations with its sum.

## Consequences with only the constant Fourier mode retained

Suppose M≤Dn³ and β=max_{t≠0}|f(t)|. Here g(x)=n⁵/M. For d≤n/(48D) each possible exterior addition contributes at least (n⁵/(2M))² to (1). Thus there is a single set of at most

    24 M² β⁴/n⁷  ≤ 24D² β⁴/n

possible exterior sites even if the erasures are chosen adversarially and separately for every target. At β≤K√n the entire list has O(D²K⁴n) members. This bounds the union of all individually admissible choices; each can have a different supporting subrow and completion. Enlarging the list by F includes the native residues.

There is an ordinary random-lift version for any such chart-free donor. Enlarge the above list to include every x for which r(x)<n⁵/(2M); the same Parseval bound applies to these low-count targets. For every remaining exterior x there are Ω_D(n) disjoint five-site witnesses. Indeed positive/negative cancellation contributes ≤12n ordered rows: cancel one of the six role pairs, then the remaining proper signed representation of x has ≤2 orders and the common site is arbitrary. Equal negative sites give ≤6n more. For an equal positive role pair a=a, the remaining pair minus one site has prescribed label 2a−x and at most two proper assignments. A cancellation there requires 2a−x∈F, possible for at most one a by signed uniqueness of x=2a−(2a−x). This costs at most 2n more assignments per repeated role pair, hence at most 12n over the three pairs. In total ≤30n rows have a repeated site. Greedily taking a five-distinct row costs at most 120n rows by the incidence estimate, yielding the matching.

Independently lift each residue representative in [0,M) by either 0 or M. For any integer z∈[0,2M) above a remaining residue, each of its disjoint witnesses independently has probability ≥1/32 to hit z as an ordinary integer, since the three positive and two negative bits give every required carry from −2 through 3. A Chernoff bound and a union bound over O_D(n³) targets give a lift where all of them have Ω_D(n) disjoint witnesses. After some fixed δ_D n arbitrary site deletions, every ordinary completion in [0,2M) is confined to the inverse image of the one common low-count list together with F. Unlike the exact Bose completion classification, this general bound does not identify every surviving residue. A large physical low-frequency peak also makes the sole constant mode a poor approximation. Formula (1) allows those peaks to be retained instead.

The accompanying exact integer test checks 30 combinations of quotient-frequency projections and deletions, with positive lower sides in four tests. The two finite-field donors and the six-site ordinary row total 540120 ordered five-tuples. Quotient projections evaluate g as a coset average, so the Parseval/Pythagorean tests need no floating-point Fourier arithmetic. No global contradiction for all cubic-bounded infinite rows follows at present.
