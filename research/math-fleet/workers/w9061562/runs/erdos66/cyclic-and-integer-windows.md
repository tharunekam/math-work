# Cyclic smoothing and ordinary integer windows

Use the notation of tagged-parabolas.md and the attribution in finite-construction-precedents.md. The natural logarithm is denoted by log and ordered representations include diagonal pairs. This extends the finite-plane construction to genuinely cyclic groups and to consecutive windows of ordinary integers. No priority claim is made.

## Arbitrary mixed widths in the cyclic group

Fix a sufficiently large prime p, 1≤K<p, H and signs from the previous note, with

    E = max_s |C_s| ≤ 1 + 2 sqrt(K log(8K)).

Such an H exists whenever p/2^K−K sqrt p−3K>0. Let M=Kp². Identify Z/MZ with (Z/KZ)×(Z/p²Z) by the Chinese remainder theorem. For 1≤a<p define a nested family D_a in this cyclic group by taking for each tag j and each x∈{0,…,p−1} the residues

    ([j], x+p((x²/h_j+d) mod p)),   0≤d<a,

where h_j=H+j. These are distinct, |D_a|=Kpa, and D_a⊆D_b for a≤b. The choice of least representatives of D_a in [0,M) will be used only in the ordinary integer construction.

**Mixed estimate.** Uniformly in the cyclic residue g and 1≤a,b<p,

    |r_{D_a,D_b}(g)−Kab| ≤ 2 E ab + 4K min(a,b).                 (2)

Here r_{D_a,D_b} counts ordered pairs from D_a×D_b. To prove this, write the target as ([t],u+pv) with 0≤u,v<p. For an ordered tag pair, lower-digit inputs x and (u−x mod p) contribute a carry exactly when x>u. Let R(w) be the set of x satisfying the original quadratic for that pair and field target (u,w), and R⁺(w)=R(w)∩{u+1,…,p−1}. The nonvanishing leading coefficient gives |R(w)|≤2 at all w.

Let w_l count ordered shifts d+e=l with 0≤d<a, 0≤e<b, extended by zero to all integer l. The sequence increases to min(a,b), possibly has a plateau, and then decreases to zero. Thus Σ_l |w_{l−1}−w_l|=2 min(a,b), including when either width is 1. For this tag pair the correction to the complete (carry-free) root count is

    Σ_l w_l (|R⁺(v−l−1)|−|R⁺(v−l)|)
      = Σ_l (w_{l−1}−w_l) |R⁺(v−l)|.

Each root input is taken modulo p before choosing its representative, and all w arguments of R are reduced in the field. Ordinary summation over the finitely supported w_l remains valid even if a+b>p. The correction is at most 4 min(a,b) in absolute value per tag pair. Summing over the K tag pairs costs ≤4K min(a,b). The carry-free part is Σ_l w_l r_A([t],u,v−l). Formula (1) in the previous note bounds its absolute difference from Kab by 2E Σ_l w_l=2Eab. This proves (2).

**Cyclic theorem.** Set K=L=floor((log p)^(1/3)). Then |D_L|²/M=KL², log M∼2 log p, KL²∼log p, and

    sup_{g mod M} |r_{D_L}(g)/log M−1/2| → 0.

Indeed (2) with a=b=L gives relative error at most 2E/K+4/L. Each term tends to zero, and K satisfies the character-pattern existence inequality. These are finite cyclic groups of unbounded order.

## Ordinary integer windows

**Theorem.** There exists a single A⊂N₀ and sequences X_j→∞ and T_j→∞ such that

    sup_{X_j≤n≤T_j X_j} |r_A(n)/log n−π/2| → 0.

The construction gives T_j asymptotic to (log X_j/2)^(1/8). It proves no uniform assertion in the intervening gaps.

Take primes p→∞ and write Q=K=W=floor((log p)^(1/4)), δ=Q^(−1/2), T=floor(Q^(1/2)), M=Kp². For integer 0≤i≤TQ set

    f(x)=(x+δ)^(−1/2),           w_i=floor(W f(i/Q)).

These integers decrease from w_0≤W/√δ to w_{TQ}≥W/√(T+δ)−1→∞. In particular 1≤w_i<p. Form the finite integer set B_p by placing in block [iM,(i+1)M) the least representatives of D_{w_i}, shifted by iM. For n=qM+r, 0≤r<M, with Q≤q≤TQ, decompose the mixed cyclic count between any two representative sets into L_{a,b}(r), counting ordinary representative sums r, and H_{a,b}(r), counting representative sums r+M. Thus L_{a,b}+H_{a,b}=r_{D_a,D_b}, and both halves are monotone in either width.

For this n the count in B_p is exactly

    Σ_{i=0}^q L_{w_i,w_{q−i}}(r) + Σ_{i=0}^{q−1} H_{w_i,w_{q−1−i}}(r).

The difference from Σ_{i=0}^q r_{D_{w_i},D_{w_{q−i}}}(r) is a sum of nonnegative differences H_{w_i,w_{j−1}}−H_{w_i,w_j}, j=q−i from q down to 1, minus H_{w_q,w_0}. Each difference counts pairs with second representative in D_{w_{j−1}}∖D_{w_j}; by nesting, each is bounded above by H_{w_0,w_{j−1}}−H_{w_0,w_j}. Those upper bounds telescope. Both the nonnegative sum and the final subtracted term are ≤H_{w_0,w_0}(r), so the absolute difference is at most r_{D_{w_0},D_{w_0}}(r)=O(KW²/δ), uniformly by (2).

As min_i w_i→∞, (2) says each mixed convolution is K w_i w_{q−i}(1+o(1)), uniformly for all indices and targets here. The real-valued Riemann sum is

    (1/Q) Σ_{i=0}^q f(i/Q) f(q/Q−i/Q) = π + O(√δ+1/(Qδ))

uniformly for Q≤q≤TQ. For details, write h=q/Q≥1. On [0,h] the integrand g(x)=((x+δ)(h−x+δ))^(−1/2) first decreases and then increases, and its maximum is ≤1/δ. Its variation is at most 2/δ, so the mesh-1/Q sum including both endpoints differs from its integral by at most 3/(Qδ). The integral is exactly π−4 arcsin sqrt(δ/(h+2δ)), by substituting y=(x+δ)/(h+2δ). This differs from π by O(√δ), uniformly for h≥1. Flooring the widths changes each positive product by a relative o(1), since W f(x)≥W/√(T+δ)→∞. Hence Σ w_i w_{q−i}=(π+o(1))QW². The outer carry error is negligible since Qδ→∞. It follows, uniformly on the integer window [QM,TQM], that

    r_{B_p}(n)=(π+o(1))KQW²=(π+o(1))log p,
    log n = (2+o(1))log p.

This proves the finite-window assertion.

For the single set, proceed inductively. Freeze a finite prefix [0,Y] containing all previous windows. Choose the next prime so large that Y/log p→0 along the induction (for instance Y/log p<1/j), with its new window wholly above Y, and the uniform approximation error below 1/j in the displayed ratio. Up to its upper endpoint, copy B_p outside the frozen prefix. Relative to B_p this changes at most Y+1 elements below every target of this new window. Each changed element occurs in at most two ordered pairs at a prescribed sum, so the count differs by at most 2(Y+1). Freeze the prefix through the new endpoint and continue. For each fixed target later changes have no effect, since all summands are nonnegative. Taking the union of the stabilized prefixes produces A. The definitions of Q,T,M give the stated multiplicative window size.

The same proof permits any fixed leading constant c>0. Replace W by floor(λ (log p)^(1/4)) with λ=sqrt(2c/π). The main term scales by λ² and all the uniform relative errors still tend to zero.

A longer window follows without changing the integral or either carry estimate. Set L=log p, h=(log L)^4, Q=K=floor(h^(1/4)), W=floor(λ sqrt(L/(KQ))), δ=Q^(−1/2), and T=floor(L/h). Then K=o(log p), KQW²∼λ²L, and the smallest real-valued width is asymptotic to λ sqrt(h/(KQ)), which tends to infinity. Also Qδ→∞ and log(TQM)=2L+O(log L). Each error term bounded above therefore tends to zero uniformly. With X=QM this gives T∼(log X)/(2(log log X)^4). More generally the same argument works for h=h(L)→∞ with h=o(L), choosing Q=K=floor(h^(1/4)) as above.

The construction leaves the all-integers question open. The vertical interval averaging controls the field-digit carry, and the monotone variation of widths controls the outer block carry. Compatibility between adjacent prime scales remains unproved.
