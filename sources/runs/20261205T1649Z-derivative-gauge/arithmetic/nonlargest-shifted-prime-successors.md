# Cancellation by any earlier prime, with a power-cutoff comparison

Suppose the ordinary totient-ratio law has a finite positive derivative at an interior x. Use the standard positive labels R_A=φ(A)/A>x, T_A=(R_A−x)⁻¹, Q_A=1+xT_A, z_A=log T_A, h_A=log A/z_A, W_A=T_A/(A z_A²), V_j(A)=h_A^j W_A for fixed integers j≥0, and U=V_1+V_0/4. Write S_j(X) for the original root horizon sum on T₀<T_A≤X, P⁺(A)≤T_A.

Fix 0<a<1, and take every genuine ordered child m=Ap with 0<v=p−Q_A≤T_A^a and T_m≤X. Let l_m=P⁺(gcd(A,p−1)), with l_m=1 when this gcd is 1. For every fixed R and M≥1,

    limsup_(X→∞) [Σ_{h_m≤R, v l_m²/p≥M} V_j(m)]/S_j(X)
                          ≪_(x,a,R,j) M^(−1/2).                       (1)

The same holds with V_j,S_j replaced by U,S_U. This controls every shared prime factor, independently of how far below P⁺(A) it occurs. No restriction on the prime supports of the actual parents, or on their comparability, appears. For v≥1 all terminal heights among these short edges need not be bounded; the following mixed-moment version retains every height. For fixed 1≤K≤M,

    Σ_{v l_m²/p≥M} V_j(m)
      ≤ O_(x,a,j)(K/M)(1+S_j(X))
        +(O_(x,a,j)(1/K)+o(1))(1+S_j(X)+S_(j+1)(X)).                 (2)

Here K,M are fixed before the horizon limit; bounded start errors may also depend on K,M and are negligible compared with S_j. In particular along the bounded-second-moment branch S_2/S_0≤B, (1) holds for U over all terminal heights, with a constant allowed to depend on B. The high-v part of (1) in fact remains true with just l_m≥p^α, any fixed α>0, when v≥K and h_m≤R: its limsup proportion is O_(x,α,R,j)(1/K). Thus a growing v globally forces an absence of shared macroscopic prime factors in this branch.

## Arbitrary fixed powers in the enlarged moment sum

For each fixed C≥1 and j≥0,

    Σ_{T₀<T_D≤X, P⁺(D)≤T_D^C} V_j(D) ≪_(x,C,j) 1+S_j(X).             (3)

This is an upper comparison, not a leading equivalent. The earlier second-moment-signed-height-dichotomy.md gives an equivalence for P⁺≤constant times T. A fixed power can permit many deleted marks over much broader scales; the following positive argument keeps all of them.

Starting from positive D, strip its largest prime while this prime exceeds the *current* T. Every new label is positive. If D'=D/p at one step, the exact relation is T_D/T_(D')=1+R_D T_D/(p−1)≤3, since p>T_D and p≥2. At the final F after n strips, P⁺(F)≤T_F, T_F≤T_D≤3^n T_F. Every stripped prime lies in [T_F,(3^n T_F)^C], by the original upper cutoff and monotonicity of T in the deletions. Given F,n, the whole unordered set determines D; dropping ordering and stopping conditions can only increase the sum. For primes in this interval Mertens gives Σ1/p≤C_C(1+log(1+n)), uniformly since T_F≥1/(1−x)>1. Hence the sum of reciprocal products of n distinct stripped primes is at most [C_C(1+log(1+n))]^n/n!, with no exceptional multiplicities.

For each such D, 1+h_D≪_(x,C)(1+h_F)(1+n²): use log D≤log F+nC(log T_F+n log 3) and log T_D≥log T_F≥−log(1−x)>0. Also W_D/W_F≤3^n/(D/F). Therefore summing (1+h_D)^j W_D over all preimages of F costs at most a constant times (1+h_F)^j W_F. Indeed the series with terms 3^n(1+n²)^j[C_C(1+log(1+n))]^n/n! converges by the root test. The labels F with T_F≤T₀ are finite because P⁺(F)≤T_F. On the others h_F is bounded below at all sufficiently large T_F by the finite-upper-density cylinder T_F≪_x F log(2F), so (1+h_F)^j W_F≪V_j(F). Summation over F proves (3), including j=0 and the empty label.

## Deleting a selected factor that is not the previous largest prime

Put l=l_m for a selected edge. Apart from bounded starts l>1 on the test in (1) or (2), since v≤T_A^a and p≍_x T_A. Set B=A/l, P=Q_A and q=Q_B. Positivity of A and multiplicativity imply exactly

    q=lP/(P+l−1),   u=l−q=l(l−1)/(P+l−1)>0.

For positive v≤T_A one has p≍_x P and p>l; thus q≍_x l, u≍_x l²/p, uniformly for primes l≥2. In particular the test forces uv≥c_x M. Also p≡1 modulo l by construction.

First impose v≤K. Then p≤K l²/M≤l². Consequently P⁺(B)<p≪_x q² and for large q all B satisfy P⁺(B)≤T_B³. They also satisfy T_B<T_A<T_m≤X. The number of starting configurations with bounded q in this part is finite, since q bounds l, p, and the prime factors of B.

For each B now consider the two formal insertions l,p, with l∤B and p>P⁺(A), and with no assumption that l>P⁺(B). The exact recurrence and proof of the congruence determinant row in reduced-height-two-prime-successor-excess.md (blob 527242d7a76a4a9dd4dcc6a53f354dcc407cba17, uniform-K proof) work verbatim with r=l. They use distinctness of the prime pair and p>l to recover its order from the reduced rational, as well as positivity and the common divisor l|(p−1); no step in the rational spacing or weight comparison uses an order relative to B. Enforcing that l is the largest shared factor only selects a subset, so each genuine actual child is retained with its original weight. The proof bounds the row by O_(x,j)(K) times the largest individual V_j, uniformly for K≤sqrt q. For these terms exact telescoping gives V_j(m)/V_j(B)≪_(x,j)1/(uv): indeed T_m=p(p−v−1)/(xv)≫_x p^(3/2) for p large, h_B is bounded below by the cylinder, and z_m≥z_B. These estimates include subunit u; in fact v l²/p≥M and v≤K also give a positive constant lower bound on u. The whole row is therefore O_(x,j)(K/M)V_j(B). Apply (3) rather than the ordered original parent list, to obtain the first term of (2).

For v≥K the test and v≤T_A^a force l≥c_(x,a)P^((1−a)/2). A fixed active A has at most O_(x,a)(1+h_A) prime divisors this large, because their log sizes are bounded below by a fixed multiple of log P. For each such l, the prime progression p≡1 mod l costs at most 1/K+O_x((1+log log(3T_A))/l) in reciprocal weight, by the interval Brun–Titchmarsh proof in all-parent-shifted-gcd-successor-bounds.md (blob 20c6c5a0499971e83c0321de4ae0369989f4fbdd). The error tends uniformly to zero since l grows at least as a fixed positive power of P. The actual one-step weight is at most O_(x,j)V_j(A)/v. The enlarged sum through A is bounded by (3) (for all large A its largest prime is at most Q_A+T_A≤T_A²) and the same bound applies to V_(j+1). This proves (2) with its indicated order of limits.

For the bounded-height version, if some selected v≥K has h_m≤R then T_m=pT_A/v≪_x P², so log A≤log m≤R log T_m≪_(x,R)log P. There are at most O_(x,a,R)(1) candidate l for this A. The preceding progression charge therefore uses S_j alone. Likewise if l≥p^α is stipulated, use the bounded number of factors at that exponent directly and dispense with the product test in this high-v part. Taking K=sqrt M gives (1). The estimates cover the subunit range whenever v l_m²/p is large, not only positive-power offsets.

## A consequence for unlimited runs of consecutive cancellations

For a genuine ordered pair of insertions B→A=Br→m=Brp with p≡1 mod r, write d_m for the reduced denominator of R_m and w_m=d_m/p. The largest prime always remains in d_m. The preceding uniform-K, two-step-defect result in reduced-height-two-prime-successor-excess.md shows that for each fixed D the entire congruence class with w_m≤D sqrt((1+u)log p), u=r−Q_B, contributes o(S_j). Indeed outside v≤K or uv≤M the corresponding limsup bounds are O(1/K) and O(1/sqrt M). Inside both, T_m=p(p−v−1)/(xv)≫_(x,K,M)p²(1+u), and log T_m≥log p. Thus the stipulated d_m is at most a fixed multiple of sqrt(T_m log T_m). The previously established all-centres denominator-dispersion argument gives o(log log X) for every fixed V_j there. Let K,M increase after the horizon.

In particular from a fixed seed, consider any number of newly adjoined increasing primes, each newly adjoined prime after the first congruent to 1 modulo the previous one. Each new prime except the final one cancels from the terminal denominator. Thus w_m divides the seed's reduced denominator, and all histories of length at least two of this kind, regardless of their branching multiplicities, contribute o(S_j). The length-one family from a fixed seed has only finitely many short outgoing primes. This is not a bound on the general prime tree: a signed excess can still come from labels without these large shifted common factors.
