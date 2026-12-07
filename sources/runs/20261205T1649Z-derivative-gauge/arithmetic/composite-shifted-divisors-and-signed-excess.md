# A prime-divisor bound for the complete shifted common factor in signed successor rows

Assume the ordinary totient-ratio law has finite positive derivative at an interior real x. For positive squarefree labels use R_A=φ(A)/A>x, T_A=(R_A−x)⁻¹, Q_A=1+xT_A, z_A=log T_A, e_A=A/T_A, h_A=log A/z_A and V_j(A)=h_A^j/(e_A z_A²), for fixed integer j≥0. U=V_1+V_0/4. The original horizon sums S_j,S_U use T₀<T_A≤X and P⁺(A)≤T_A. Take the genuine ordered children m=Ap, p>P⁺(A) prime, with 0<v=p−Q_A≤T_A^a for any fixed 0<a<1, and T_m≤X.

For nontrivial squarefree d set y(d)=d/(d−φ(d)). Assign the actual child the score

    H(m)=(v/p) max_{d>1, d|gcd(A,p−1)} d y(d),

with maximum zero when the gcd is 1. For every fixed R and M≥1,

    limsup_(X→∞) [Σ_{h_m≤R, H(m)≥M log p}U_m]/S_U(X)
                               ≪_(x,a,R) M^(−1/2).                    (1)

For every fixed j over *all* terminal heights,

    Σ_{H(m)≥(log p)^(j+2)} V_j(m) = o(S_j(X)).                        (2)

In particular the full U subtotal above (log p)³ is negligible. The maximizing divisor can use any number of shared primes, anywhere in the ordered history. No prime factor of d is required to exceed a stipulated threshold. For example two shared prime factors of sizes p^(2/5+o(1)) give d y(d)=p^(6/5+o(1)); their true successors with v≥p^(−1/5+ε) form a negligible sector for each fixed ε>0. A single-factor bound would not detect that example. The result keeps the true 1/v kernel to arbitrarily small positive offsets.

## Exact fraction for simultaneous deletion of the chosen primes

Choose a maximizing d by any fixed tie convention on a nonempty tested label, and put B=A/d, y=y(d), q=Q_B and u=y−q. All these squarefree sublabels are positive. Multiplicativity gives

    q=y Q_A/(Q_A+y−1),     u=y(y−1)/(Q_A+y−1).
    
Here 1/(1−x)<y≤P⁻(d)≤d≤p−1 (replace the strict lower bound by ≥ if needed). In fact R_d≥R_A>x, and comparing with the individual smallest prime factor bounds y above. Also p≍_x Q_A on the true range v≤T_A, so q≍_x y, and (y−1)/y=R_d>x. The complete two-step defect is exactly

    c=e_m/e_B=(d/y)u v = d(y−1)v/(Q_A+y−1) ≍_x d y v/p.               (3)

This is a grouped deletion with a rational y, not a claim that d was inserted in prime order. B may retain prime factors larger than all or some of d.

The positive fraction

    z=dp/[p(d−φ(d))+φ(d)] = p/t,
    t=1+(p−1)(d−φ(d))/d = (p+y−1)/y

is in lowest terms. Indeed d|(p−1) makes t a positive integer, t<p since R_d>0, and the numerator p is prime. The value z determines (d,p): R_(dp)=1−1/z determines the squarefree label dp by Euler-ratio injectivity, and its largest prime is p. Thus even with all d varying each distinct pair is counted genuinely. The elementary identities are

    yp−q(y+p−1)=u v,    u(y+p−1)=y(y−1)+u v,
    a'=1/[t(z−q)]=y/(uv)=d/c,     T_m=T_B p a'.

In particular z>q. For v≤K, y≥K and K≥1, we have

    t²(z−q)=v[y(y−1)+u v]/y² ≤2K.                                    (4)

For any T≤a'<2T the reduced fractions therefore have t≤4KT. At most one has t<T: two such denominators t₁≤t₂<T have gaps from q≤1/(Tt₁), smaller than their mutual rational spacing 1/(t₁t₂). For each 2^iT≤t<2^(i+1)T, i≥0, all fractions lie in (q,q+2^(−i)/T²] and have spacing ≥2^(−2i−2)/T². Summing O(2^i) over 2^i≤4K leaves O(K) possible pairs in the whole a' dyad. This argument extends the prime-pair determinant in branching-two-prime-determinant-rows.md (blob 53269b858b9ed1f9c359193d8ca6d392191d2c17) to all squarefree groups simultaneously.

## Counting the complete positive core pool on a long logarithmic block

Partition L≤log p<2L with L running through powers of 2. For all squarefree B with primes ≤exp(2L), and 1<q=Q_B≤C exp(2L), one has

    Σ_B q(1+log B/L)^j / B ≪_(x,j,C) L^(j+2).                         (5)

There is no fine terminal test here and no assumption that B is in the original parent list. For a dyad Q≤q<2Q use the independent ordinary prime prefix through exp(4L) and its exact pattern mass V(exp(4L))/φ(B)≫1/(LB), where V is Mertens' product. The prefix hit R_B∈x+(0,C_x/Q] has probability O_x(1/Q): conditionally its independent remaining Euler loss has mean O(exp(−4L)), hence probability at least 1/2 of loss ≤1/Q, and apply full bounded upper density. Treat bounded Q by the trivial bound. This window inclusion follows from R_B−x=x/(q−1) for Q large.

The prefix has uniformly bounded E exp(log B/L), from exp(w)−1≪w on [0,4] and Σ_{l≤exp(4L)} log l/l≪L. On log B/L≤C_j(1+log Q) multiply the hit probability by O_j((1+log Q)^j). Above that threshold exponential moments cost O_j(Q⁻²) after increasing C_j. Consequently the sum of (1+log B/L)^j/B on the Q-bin is O_(x,j)(L(1+log Q)^j/Q). Multiply by 2Q and sum over O_C(L) dyads, proving (5).

## Bounded terminal height

Set K=sqrt M, fixed before X→∞. For v≤K in (1), since d≤p and H≥M L we have y≥ML/K and c≳_x ML. Thus (4) applies for all sufficiently large L. As a'=d/c≤exp(2L)/(c_xML) and a'≥t/(2K)≥1/(2K), there are O(L) dyads of a' on this entire log-p block, with an absolute implied constant once its start is large enough depending on K,M. For each fixed B there are consequently O(KL) true (d,p) pairs. A terminal with h_m≤R has U_m≤(R+1/4)W_m. Also T_m=p(p−v−1)/(xv)≫_x p^(3/2) eventually for v≤K, so its full weight costs O_(x,R)(q/[BML³]) by (3). Using (5) with j=0 gives O_(x,R)(K/M) for the entire block with every parent included. Since p≤T_m≤X there are O(log log X) such blocks.

For v≥K, the score threshold and v≤T_A^a imply d²≥dy≥c_(x,a) p^(1−a) M log p. Thus log gcd(A,p−1)≫_a log Q_A. Every relevant A has log A≪_(x,R)log Q_A since v≥1, T_m=pT_A/v≪_x Q_A² and h_m≤R. Use the actual reciprocal gcd row upper from all-parent-shifted-gcd-successor-bounds.md (blob 20c6c5a0499971e83c0321de4ae0369989f4fbdd),

    Σ_{v≥K, gcd(A,p−1)≥G}1/v ≪_x [log A/K+(1+log log(3A))²]/log G.

This gives O_(x,a,R)(1/K)+o(1) per row. The exact kernel U_m/U_A≪_x1/v and enlarged-to-original comparison give the same proportional bound relative to S_U. The bounded-height comparison on the low portion uses S_U≫_x log log X at a positive derivative. With K=sqrt M these prove (1), including the order of limits.

## All terminal heights

For (2) partition the same log-p blocks with h=log L, K=L/sqrt h. On v<K the score gives y≥L^(j+2)/K≥K and c≳_x L^(j+2). Again 1/(2K)≤a'≤exp(2L)/(c_x L^(j+2)), so O_j(L) dyads suffice and at most O_j(KL) pairs come from each B. Since log d≤log p<2L and log T_m≫L for v≤K, the individual term is

    V_j(m) ≪_(x,j) q(1+log B/L)^j / [B L^(j+4)].

Use (5) to bound this entire low-v contribution by O_(x,j)(K/L)=O_(x,j)(1/sqrt h) per block. Summing over powers of two L≤log X gives O_(x,j)(1+sqrt(log log X)), negligible against S_j(X)≫_x log log X.

For the high piece one may truncate log A≪L²/log L at summable cost. To verify, on a dyad P≤Q_A<2P, let L₀=log P, h₀=log L₀. The enlarged parent prefixes have P⁺(A)≤c_x P. For an ordinary independent prefix through c_xP the mark count N has mean O(h₀); the elementary factorial tail, or exponential tilt at L₀/h₀², gives E[(1+N)^j 1_{N>2L₀/h₀}]≤exp(−(2−o(1))L₀). Each h_A≪_x1+N, and undoing the Mertens atom gives a dyadic V_j bound O_(x,j)(P/L₀) times that tail. For v≥1 the entire outgoing row has at most an extra O_(x,j)(1+h₀) factor by the ordinary interval Brun–Titchmarsh reciprocal estimate. The result is summable. Remaining parents satisfy log A≤O_x(L₀²/h₀), as each mark is ≤c_x P.

Again the score and the short upper offset imply log gcd(A,p−1)≫_a L₀. Since log p=L₀+O_x(1) and L≤log p<2L, the varying cutoff v≥K implies v≥c L₀/sqrt(h₀). For each remaining A the displayed gcd inequality gives

    Σ 1/v ≪_(x,a) 1/sqrt(h₀)+(1+h₀)²/L₀=o(1)

uniformly through these high-v children. Every real parent has T_A<T_m≤X and P⁺(A)<p≤Q_A+T_A. The exact V_j(m)/V_j(A)≪_(x,j)1/v and enlarged prefix bound give o(S_j). Bounded starting scales contribute only a finite sum. This proves (2).

The inequalities do not control the sector with no shifted common factor, or the many other cases whose maximizing divisor score stays below the stated bounds. In particular they do not establish the complete signed comparison for Erdős 50.
