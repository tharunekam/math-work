# Many ordinary shifts with logarithmically many exact coincidences

Let T(n)=n(n+1)/2 and F(n)=D(T(n)). Fix a modulus M≥1, a residue a modulo M and real exponents 1≤θ<2 and θ/2<β<1. Put H=⌊N^θ⌋. For all sufficiently large N there are

    ≫ H N⁻¹ exp(c√log N) log N

distinct integer shifts v in [H,2H) congruent to a modulo M for which

    #{N^β≤n<N : F(n)+v is triangular} ≥ κ log₁₀ N.

Here c and κ are positive constants. Each shift individually has this many distinct input indices. Thresholds and implicit constants may depend on the fixed parameters.

To prove this, first enlarge M as necessary to 10^k m divisible by M, with k≥1 and gcd(m,10)=1, and choose any one lifting residue. Write C_k(a) for the factor in [the shifted local theorem](SHIFTED-RESIDUES.md), and A for its decade integral. The mean number of coincidences per admissible shift in the stated box is asymptotic to L log₁₀ N, where L=(1−β)A C_k(a)>0. Indeed the same period count gives, at each n, the local factor r_M(F(n)+a) times the divided difference [J(F(n)+2H)−J(F(n)+H)]/H, with total rounding error O_M(N/H). Here J is the inverse triangular function. This divided difference is at most J′(F(n)). Outside the finitely many repdigit neighborhoods of relative width η in each decade it is asymptotic to J′(F(n)) uniformly on n≥N^β, because F(n)≫_η n² and θ<2β. The omitted neighborhoods cost O_M(√η)+o_M(1) per decade by [the spacing estimate](REAL-LOCAL-MASS.md). The complete decades have count (1−β)log₁₀ N+O(1), and the two end pieces cost O_M(1). Let η tend to zero.

Take κ=L/4. For sufficiently large N the mean exceeds 2κ log₁₀ N. Discarding all shifts with fewer than κ log₁₀ N hits leaves a total of at least κ log₁₀ N times the original number of shifts, which is asymptotic to H/M. The [uniform shifted square sieve](GLOBAL-INDEX-BOUND.md) bounds every individual contribution by O(N exp(−c√log N)), uniformly for v<2N^θ. Division proves the claimed lower bound. At θ=1 this already gives more distinct shifts than any fixed power of log N, in each fixed congruence class and in each sufficiently large dyadic shift interval. The positive shifts in these intervals grow with N. The unshifted infinitude problem remains open.
