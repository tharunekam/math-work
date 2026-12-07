# Finite total weight from successors of parents near a primorial

Let the ordinary totient-ratio law have bounded upper symmetric density at a fixed interior x. For a positive squarefree label A write R_A=φ(A)/A>x, T_A=(R_A−x)⁻¹, q=Q_A=1+xT_A, y=P⁺(A), N_A=∏_{l≤y}l (l prime), and E_A=N_A/A. Restrict to q above a sufficiently large fixed constant. For positive squarefree n use e_n=n/T_n, z_n=log T_n, r_n=log n/z_n, W_n=T_n/(n z_n²), U_n=(r_n+1/4)W_n, and V_k(n)=r_n^k W_n for integers k≥0. The distinguished children are the true ordered n=Ap with prime p>y and 0<v=p−q≤T_A. All sums below retain every such prime and the individual parent multiplicities.

For **every fixed c<x log(2)/4**, all these children from parents with

    log E_A ≤ (log q)/2 + c (log q)/(log log q)                        (1)

have finite total U weight. The same holds for every fixed V_k. There is no upper height, terminal horizon or lower offset cutoff in this assertion. In particular these true entries can be removed before any fixed-moment signed lower comparison, retaining the entire continuous model. In the escaping-moment argument the removal may be made before layer-cake transfer, fixed degree by fixed degree.

If additionally log y≤(C+o(1)) log log q uniformly for some fixed C>0, the same proof allows any fixed c<log(2)/(4C). For example the elementary complement argument applies if θ(y)≤(3/2)log q+c(log q)/(log log q) for c<log(2)/4. A stronger pure logarithmic cutoff for this last special case already follows by using the previous bounded-list input, as recorded below. The all-height moving-complement test (1) covers a different range.

## Individual and outgoing weights

The finite upper density cylinder bound gives T_n≪_x n log(2n) at sufficiently large T_n on all squarefree labels. For completeness, prescribe exactly n through cutoff n². Its mass is ≫1/(n log(2n)); the independent omitted expected Euler loss is O(n⁻²). Markov gives fixed positive conditional probability in a radius O(n⁻²) about R_n. Bounded upper density then forces |R_n−x|+O(n⁻²)≫1/(n log(2n)). Bounded n contribute only finitely many nonzero gaps. In particular log A≥log q−O_x(log log q), since this is immediate for A≥q and follows from q≪_x A log(2A) otherwise.

Uniformly for every fixed k, V_k(n)≪_{x,k}1/log(2n) for z_n sufficiently large. If z_n≥(log n)/2 this follows directly from the cylinder and r_n≤2. Otherwise, with z_n bounded below, the factor exp(z_n−log n)≤n^(−1/2) absorbs each fixed log power. This applies separately to k=0 and k=1 for U.

Every parent has at most one prime at 0<v<1. Its whole weight is O_{x,k}(1/log A), using the preceding bound on the genuine child (T_n≥p). At 1≤v≤T_A the exact identities e_n=e_A v, T_n=pT_A/v, q<p≤q+T_A imply

    V_k(n)/V_k(A) = (log n/log A)^k (z_A/z_n)^(k+2) / v ≪_{x,k} 1/v.

Here p≍_x q and log A≥(1−o(1))log q; z_n≥log p≥log q. The interval Brun–Titchmarsh bound on the dyadic positive offsets gives Σ 1/v ≪ 1+log log q: an offset interval [D,2D) contains O(D/log(2D)) primes, also for bounded D by increasing the constant. Thus the entire outgoing row has weight O_{x,k}((1+log log q)/log A). No weight from a parent is replaced by a single representative successor.

## Sparse parents in two scale variables

Write ℓ=log q and h=log L when ℓ belongs to a block beginning at L. We may assume c≥0, since a negative c gives a subset of the case c=0. Under (1), E_A≤exp(0.6ℓ) eventually. Because R_A=R_(N_A)/R_(E_A)>x, Mertens' product and the elementary minimum of φ(e)/e give

    log y ≤ (1/x+o(1)) log ℓ.                                         (2)

Indeed y→∞ uniformly on ℓ→∞ since θ(y)≥log A≥(1−o(1))ℓ. For e≤exp(0.6ℓ), R_e≥(e^(−γ)−o(1))/log ℓ uniformly. The least ratio with a given number of prime divisors is attained by the primorial of that many primes, which is ≤e; its last prime is O(log(2e)) by the prime number theorem. Bounded e obey the same lower estimate automatically. Also R_(N_A)=(e^(−γ)+o(1))/log y. This proves (2). Use C=1/x, or the better fixed C in the uniform variant.

Take a small fixed d>0 with 2c+4d<log(2)/(2C). Partition all large ℓ into consecutive blocks [L,L+s), s=dL/h. Within that block partition t_A=θ(y)=log N_A into intervals of the same width s, starting at zero. In a nonempty cell choose the largest actual y and take N to be its primorial. Bound (2), or the given sharper bound, makes the set finite. All its parents divide N. For every common complement E=N/A in the cell,

    log E ≤ L/2 + (c+2d+o(1))L/h,     log P⁺(E) ≤ (C+o(1))h.          (3)

The first bound uses t_N−t_A<s and ℓ<L+s. Empty complements need no largest-prime convention in this inequality.

Two distinct such parents A,B have R_A=R_N/R_E, R_B=R_N/R_F with E=N/A, F=N/B. Distinct squarefree labels have distinct Euler ratios: cancel common primes and use the largest prime in the symmetric difference. Consequently

    |R_A−R_B| ≥ x·2^max(0,min(ω(E),ω(F))−1)/(E F).                    (4)

Indeed |R_E−R_F|=|Fφ(E)−Eφ(F)|/(EF), the nonzero numerator is divisible by the common displayed power of 2, and R_N/(R_E R_F)≥max(R_A,R_B)>x. If one of log E, log F is <L/2−K L/h with a sufficiently large fixed K, (3) and even the trivial numerator in (4) give a gap ≫e^(−L) exp(L/h). Otherwise both complements have at least (1/(2C)−o(1))L/h prime factors by (3). Their common power of 2 then gives a gap at least e^(−L) exp(ηL/h) for some fixed η>0, by the strict choice of d. Yet all the parent ordinates in this cell belong to x+(0,O_x(e^(−L))], since R_A−x=x/(q−1). Therefore each cell contains at most one parent.

For L large we have t_A≤L^B for some B=B_x (or B depending on the stated C) by (2) and the Chebyshev bound. On a t-cell beginning at i s, every parent has

    log A ≥ max(L−O_x(h), i s−0.6(L+s)).

Consequently the sum of 1/log A over this whole ℓ-block is O_x(h/s)=O_{x,d}(h²/L). To see this, the O(L/s) initial cells cost O(1/s), and the later ones contribute at most a harmonic sum O(log(L^B)/s). Including the full outgoing row gives O_{x,k,d}(h³/L). The ℓ-blocks with exp(j)≤L<exp(j+1) number O_d(j+1), since consecutive endpoints differ by dL/log L. Summing O_{x,k,d}((j+1)^4 exp(−j)) proves the finite total claimed in (1). This is an absolute bound at an individual real centre. The retained continuous comparison may still overestimate the removed family.

## Using previous bounded-list results on entire outgoing rows

The previous worker proof predecessor-sieve-plotkin.md (blob 667860c5c5133886bdcb298eb5e87a08bd25be0c) uniformly bounds the fine-window list when the cutoff is ≤2.0003 log H. Thus for every fixed κ<2.0003 the total genuine outgoing V_k and U from parents with y≤κ log q is finite. Choose b>1 with bκ<2.0003 and put ℓ∈[L,bL), iterating these blocks geometrically. All such parents lie in one interval of length O_x(e^(−L)) and have y≤2.0003 L, so their number on the whole block is bounded by the earlier theorem with H=e^L. Each outgoing row costs O((log L)/L). This is summable over the exponentially growing sequence of L. The same conclusion at κ=2.0003 follows if the earlier estimate is known on a fixed larger interval of constants; no such endpoint extension is needed here. Similar block applications of rough-product-bounded-lists.md (blob 243d3c35798f4a578f72fd2b10e209adb8f77396) hold with strict parameter margins. Those list results and their previous terminal o(log log X) consequence are antecedents. The argument here instead charges every ordered outgoing successor of each qualifying parent and proves an absolute finite total.

The diluted height tails and the bounded-height signed problem can still use parents with much larger omitted products and supports outside these prefix bounds. The estimates do not control their genuine reciprocal-prime sums and do not resolve Erdős 50.
