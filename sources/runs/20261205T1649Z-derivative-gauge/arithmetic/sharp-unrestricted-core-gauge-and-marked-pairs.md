# A sharp integral test for the unrestricted squarefree core sum and a nonadjacent two-prime consequence

Fix 0<x<1. For positive squarefree labels m, put R_m=φ(m)/m>x, T_m=1/(R_m−x), e_m=m/T_m, h_m=log m/log T_m, and V_j(m)=h_m^j/[e_m(log T_m)^2] for each fixed integer j≥0 (h^0=1). Write H_m=max(1,log P⁺(m)/log T_m), with P⁺(1)=1. Fix a starting time T₀>1. Let S_j(X) sum V_j(m) over T₀<T_m≤X and P⁺(m)≤T_m. T_m≥1/(1−x)>1 always.

## The complete core pool with a decreasing height weight

For every fixed interior x, every a≥1 and every X≥T₀ one has, uniformly in a and X,

    Σ_{T₀<T_m≤X, P⁺(m)≤T_m^a} V_j(m)
        ≪_(x,j,T₀) a^(j+1) [1+S_j(X)+S_0(X)].                       (1)

If the ordinary Euler-ratio law has bounded upper symmetric density at x, the cylinder inequality T_m≪_x m log(2m) gives h_m≫_x1 at large times; the two sums on the right may be replaced by 1+S_j(X). The main estimate itself needs no density or derivative hypothesis.

Let Ψ:[1,∞)→[0,∞) be finite-valued and nonincreasing. The unrestricted sum over squarefree m with T₀<T_m≤X obeys

    Σ V_j(m) Ψ(H_m) ≪_(x,j,T₀)
        [ Ψ(1)+∫₁^∞ y^j Ψ(y)dy ] [1+S_j(X)+S_0(X)].                 (2)

Conversely, if at least one positive squarefree C has T₀<T_C<X, divergence of the displayed integral forces the unrestricted left side to be infinite at that same fixed horizon. Thus the exact power threshold for Ψ(y)=y^(−s) is s>j+1. At the equality exponent, Ψ(y)=y^(−j−1)(1+log y)^(−b) has finite sum if and only if b>1. No upper density or derivative hypothesis is required for this fixed-horizon classification.

### Stopping at an eligible core

Given m, successively delete its largest prime p precisely while p>T_current. The process terminates, at worst at 1, at a unique positive core C with P⁺(C)≤t=T_C. A deletion from n to n/p gives

    T_(n/p)/T_n=(p−1)/(p+x T_n),          e_n/e_(n/p)=p T_(n/p)/T_n.

All times decrease during deletion. Reverse a chain and call the deleted prime set D. The primes are strictly increasing upon reinsertion and all exceed t. Given C and this set there is at most one original label. The exact growth F=T_m/t≥1 satisfies

    F=∏_(insertions with new label n) (p+xT_n)/(p−1),
    1/e_m=(F/e_C) ∏_(p∈D)1/p.

Each factor is ≤4 because p>T_n, p≥2 and x<1. Every reconstruction from a label with T_m≤X has t≤X. Eligible cores with t≤T₀ contribute a fixed finite total before reinsertion, since their prime divisors are bounded by T₀.

### A bound on every interval of growth

Fix C and take a dyad G≤F<2G for G=1,2,4,... . Any candidate with P⁺(m)≤T_m^a now has t<p≤(2Gt)^a at every insertion. Define

    w_p = (1/p) min(4,(p+2Gt)/(p−1))² .

The actual chain gives F≤F²/G, hence

    F ∏_(p∈D) (1/p) ≤ G^(−1) ∏_(p∈D) w_p.                         (3)

This is an upper bound on genuine chains that may now be summed over all subsets of the interval. Both the square and the growth restriction are needed in this step.

For t<p≤2Gt we have w_p≤16/p. For p>2Gt the excess over 1/p is O(Gt/p²+(Gt)²/p³)=O(Gt/p²), whose sum over all integers above 2Gt is O(1). Mertens' reciprocal-prime estimate gives, uniformly in a≥1 and G≥1,

    Σ_{t<p≤(2Gt)^a} w_p
       ≤ log a + 16 log(log(2Gt)/log t) + O_x(1)
       ≤ log a + 16 log(1+log(2G)) + O_x(1).

Indeed the unmodified 1/p mass of the whole interval contributes log a plus one copy of the log-log difference, and the extra small-prime mass costs at most fifteen copies. The uniform Mertens remainder is bounded; t≥1/(1−x) treats the finite initial range. Consequently the sum of products of w_p over all subsets is at most O_x(a(1+log(2G))^16). The three prime sums used here and below are recorded together in [Mertens' theorem, Theorem 9.24](https://personal.science.psu.edu/rcv4/FACPRIM.pdf#page=154).

Under the corresponding normalized subset weights the bits are independent with probabilities w_p/(1+w_p). Put z_p=log p/log(Gt). Uniformly z_p/a≤log(2Gt)/log(Gt)≪_x1. Also Σ w_p z_p ≪_x a by w_p≤16/p and Σ_(p≤Y) log p/p≪log(2Y). The exponential moment of Z=Σ_(p∈D) z_p at parameter 1/a is therefore O_x(1), by multiplying the one-prime moments and using exp(z_p/a)−1≪_x z_p/a. In particular E Z^j≪_(x,j) a^j. The terminal height obeys h_m≤h_C+Z. Since log T_m≥log t, (3) and the subset moment bound show that this entire growth dyad costs at most

    O_(x,j)( G^(−1)(1+log(2G))^16 a^(j+1) [V_j(C)+V_0(C)] ).

The dyadic sum in G converges. Summing over the unique eligible cores through the original horizon proves (1). Decomposing H_m into [2^k,2^(k+1)) proves (2), since for k≥1, 2^(k(j+1)) Ψ(2^k) is at most a j-dependent constant times ∫_[2^(k−1),2^k] y^j Ψ(y)dy.

### Why the integral condition is necessary

Choose any fixed C with T₀<t=T_C<X. Take L>P⁺(C) sufficiently large, and for each large prime p>L build m=Cdp, where d runs over squarefree products of primes in (L,p). Its largest prime is p. The total of 1/d is ∏_(L<l<p)(1+1/l)≫_L log p. Under these normalized weights the probability of selecting l is 1/(l+1); thus E Σ_(l|d)1/l ≤Σ_(n>L)1/n². As R_C>x+1/X, choose L so large that with probability at least one half the total Σ_(l|dp)1/l is small enough for R_m≥R_C(1−Σ_(l|dp)1/l)>x+1/X. On this event t≤T_m<X and H_m≤log p/log t for sufficiently large p. Its contribution is at least a constant depending on C,t,X,j times

    (log p)^(j+1) Ψ(log p/log t)/p.

Summing the distinct largest primes proves the lower assertion. In detail take prime intervals exp(2^k)<p≤exp(2^(k+1)). Their reciprocal sums approach log 2 by Mertens. Monotonicity bounds the corresponding series below by a constant times Σ_k 2^(k(j+1)) Ψ(2^(k+1)/log t), which diverges precisely when ∫ y^j Ψ(y)dy diverges. Constant rescaling of the argument preserves convergence.

### A prime cutoff of exponent tending to one

If η(t)≥0 tends to zero, then replacing the eligible condition P⁺(m)≤T_m by P⁺(m)≤T_m^(1+η(T_m)) adds o(S_j(X)+S_0(X)) when this denominator diverges. Assume η is bounded on bounded intervals, or apply the claim at large T_m with a fixed polynomial cap on the initial range. At bounded upper density with S_j(X)→∞ the extra mass is o(S_j(X)).

Take η*(t)=sup_(s≥t)η(s). For each fixed G the permitted primes eventually lie between t and (2Gt)^(1+η*(t)). Their reciprocal sum tends to zero as t→∞: the number of dyadic prime intervals is O_G(1+η*(t)log t), each of reciprocal mass O(1/log t) by Chebyshev. Discard the empty subset, the only eligible label at this core with no insertion. For a fixed G and a bounded exponent cap, z_p is bounded, so Σ_(D≠∅) (1+Σ z_p)^j ∏ w_p=o(1), by the nonempty exponential-moment product (its constant term is one). Multiplying by V_0(C)+V_j(C) bounds the corresponding true excess. The preceding summable bound in G with a=2 handles the remainder uniformly at large t. Thus the whole excess from C is o(V_0(C)+V_j(C)) at large t. Each of the finitely many eligible cores with bounded t contributes a bounded amount by the same growth-bin argument with the global cap on η. Truncate this initial part before taking X→∞.

### A local bound for a fixed prime cutoff

For fixed a≥1, under bounded upper density, Z≤T_C<2Z and P⁺(C)≤Z^a have total V_j(C) weight O_(x,a,j)((log Z)^(j−1)). To see it, use the ordinary independent prefix through 10Z^a. The exact pattern C has probability ∏_(p≤10Z^a)(1−1/p)/φ(C) ≫_a 1/(C log Z). The tail has mean Euler loss O(1/Z), so with probability at least one half its loss is O(1/Z). Independence and the bounded upper density show that the probability of a prefix hit R_C∈x+[1/(2Z),1/Z] is O_x(1/Z). The normalized prefix height h'=log C/log Z has bounded exponential moment at parameter 1 by Σ_(p≤10Z^a) log p/p≪_a log Z. Split it at 6log Z to obtain E[(h')^j 1_hit]≪_(x,a,j)(log Z)^j/Z. Undo the atom and use T_C≤2Z. This separate estimate controls fixed-width time bins, including O(1/log Z) for j=0 and O(1) for j=1.

## An exact fixed-horizon limit as the prime cap grows

Let μ denote the ordinary Euler-ratio law (independent marks of probability 1/p). For every fixed finite X>T₀, whether or not x has bounded upper density,

    lim_(a→∞) a^(−j−1) Σ_{T₀<T_m≤X, P⁺(m)≤T_m^a} V_j(m)
      = e^γ d_j ∫_{T₀<T(R)≤X, R>x} R T(R)/log T(R) dμ(R),             (4)

where T(R)=1/(R−x), γ is Euler's constant, and d_j is the jth moment of the nonnegative random variable defined by the moment-generating function

    E exp(λD) = exp[∫₀¹ (exp(λu)−1) du/u].

Equivalently it is the sum of points of a Poisson process with intensity du/u on (0,1], a finite sum in the sense of convergent nonnegative series. In particular d₀=d₁=1 and d₂=3/2. The time horizon is fixed before a tends to infinity.

Expose the ordinary prefix up to z, with random squarefree product C_z, ordinate R_z and log height L_z=log C_z/log z. The exact point mass of a prefix m is V(z)/φ(m), where V(z)=∏_(p≤z)(1−1/p). Under this law the pair (R_z,L_z) converges in distribution to (R,D), with independent coordinates R of law μ and D as above. To see the height limit, take logarithms of the independent moment-generating factors at any fixed real λ. The sum of quadratic remainder terms tends to zero, by dominated convergence against Σ p^(−2) and the fact (exp(λ log p/log z)−1)/p→0 for every fixed p. The linear sum tends to the displayed integral: Σ_(p≤z^v)log p/(p log z)→v for 0<v≤1, and (exp(λu)−1)/u extends continuously at zero. These moment-generating bounds also give uniformly bounded moments of every fixed order. To see independence, freeze the primes up to any fixed w. Their contribution to L_z is uniformly o(1), and the remaining height is independent of their ordinate. Meanwhile R_z differs from that frozen ordinate by expected absolute error at most Σ_(p>w)1/p², which tends to zero. Let z and then w tend to infinity. The infinite-product value is positive almost surely, since its total expected logarithmic loss is finite. Its law has no atoms: condition on the positive tail beyond w, use injectivity of finite squarefree Euler ratios, and bound the maximal mass of a prefix by V(w)→0. Injectivity follows on canceling the common primes of two different supports and examining their largest differing prime.

On a fixed time interval I⊂(1,∞) with compact closure and a fixed cap z=exp(ac), c>0, the exact unnormalized sum is

    (log z)^j/V(z) · E[1_{R_z>x,T(R_z)∈I} R_z T(R_z) L_z^j/(log T(R_z))^(j+2)].

Mertens' product asymptotic gives 1/V(z)∼e^γ log z. The joint limit, its uniform height moments, and absence of mass at the two time endpoints imply convergence after division by a^(j+1) to e^γ c^(j+1) d_j times the corresponding R-integral. Finally, partition the compact interval [log T₀,log X]. On a cell with endpoints c₁,c₂ the moving cap lies between exp(a c₁) and exp(a c₂). Squeeze the nonnegative integrals and refine the partition. The factor (log T(R))^(j+1) from the moving cap leaves exactly 1/log T(R) in (4). If a strict-horizon label exists, the integral is positive, by fixing its finite primes and forcing the expected remaining Euler loss small; thus the power a^(j+1) in (1) is sharp at finite X.

For j=0, write I(X) for the integral in (4). There is a density-free comparison S₀(X/2)≪_(x,T₀)1+I(X)≪_(x,T₀)1+S₀(X) for large X. The second inequality follows by (1) and (4). For the first, start at each eligible C with large t=T_C≤X/2. Attach any squarefree subset of primes t²<p≤t^a, a≥2, whose reciprocal sum is ≤1/(4t). The Euler loss is at most this much, so the resulting label has t≤T_m≤(4/3)t<X and cap P⁺(m)≤t^a≤T_m^a. All appended primes exceed the time of every intervening child and are removed first in descending order, so these families are disjoint over C. Under reciprocal subset weights the mean reciprocal sum is ≤Σ_(n>t²) n^(−2)=O(1/t²); for all large t a fixed proportion of the weight is retained by Markov. The total reciprocal weight is ≫a uniformly for a≥2, by the product estimate on that interval. Each retained m contributes at least a fixed multiple of V₀(C) times the reciprocal of its appended prime product, by the exact time quotient. Sum and use (4) with a→∞. For bounded t, the original eligible cores are finite. Consequently divergence of the true eligible degree-zero series is equivalent, for every x∈(0,1), to divergence of the continuum potential ∫ R T(R)/log T(R) dμ(R) as its upper time horizon tends to infinity. If a finite positive right derivative D₊ exists at x, partial summation from μ((x,x+s])∼D₊s gives I(X)∼xD₊ log log X.

## Marked pairs need not be adjacent

Fix any two prime divisors r<p of a positive squarefree terminal m and let B=m/(rp), A=m/p. Write q=1+xT_B, u=r−q, v=p−Q_A. Both sublabels are positive, as are the two offsets. No condition on the other prime factors of B is needed for the identities or the integer-point counts. With y=rp/(r+p−1) and Q_m=1+xT_m, one has

    v=p(p−1)/(p+xT_m),      q=y Q_m/(Q_m+y−1),
    Δ=uv=rp−q(r+p−1),      e_m=e_B Δ.

When 0<v≤1 and r<p, u²<q(q−1)+u, so u<q. Suppose the remaining support obeys P⁺(B)≤T_B^a for some fixed a. Every uniform o(V_j(B)) row estimate in short-two-prime-tangents-and-cube-root.md or huxley-adaptive-two-prime-strip.md now gives o(S_j(X)) for the weighted number of its marked pairs over T_m≤X, provided the original S_j diverges. In particular this holds at a hypothetical positive finite derivative. Indeed swapping the summation to B counts each marked pair separately and each row still satisfies the same upper bound after dropping the ordering relative to the primes of B. The time of B is less than T_m, and (1) supplies the entire eligible budget. For bounded starting times in the specified first-offset ranges r,p are bounded, and so is every remaining prime under the stated cap. The same comparison applies to U=V_1+V_0/4. The elementary and Huxley strip arguments retain their first-offset restrictions.

For terminals in the original eligible list, no cutoff on either marked prime relative to the largest prime is needed wherever Δ≥1. In fact 0<v≤1 gives 1≤u<q. Then r≤2q and p=q+q(q−1)/u+v≤2q². The exact T_m=T_B rp/Δ shows T_m≪_x q⁴. Therefore P⁺(B)≤P⁺(m)≤T_m≤T_B^5 once q is large. At bounded q these inequalities bound the entire prime support. The all-pair sum over eligible terminals follows from (1) with a=5, even with arbitrary intermediate primes between r and p and larger primes remaining in B.

### A terminal-only restriction on short gaps between prime factors

Fix δ∈(0,1], c∈(0,1), A₀>0 and any L(t)→∞. For each m, count all unordered prime-divisor pairs r<p satisfying

    P⁺(m)^δ ≤ p,       c p ≤ r < p,       p−r ≤ A₀ sqrt(p),
    p²/x ≤ T_m ≤ p³/L(p).                                              (3)

Their multiplicity times V_j(m), summed over T_m≤X, is o(S_j(X)) if S_j(X) diverges. The same is true with U and S_U. If the terminals also satisfy the original eligibility condition P⁺(m)≤T_m, the first restriction P⁺(m)^δ≤p may be deleted entirely. In particular for P=P⁺(m), any fixed ρ∈(0,1) and L(P)→∞, throughout P²/x≤T_m≤P³/L(P) the weighted count of pairs ρP≤r<p≤P, p−r≤A₀sqrt(P), is o(S_j(X)). This assertion includes pairs with one or both marked primes below the last two prime factors.

Indeed (3) yields 0<v≤1 directly, and v is comparable with p²/T_m. Since y is comparable with p and Q_m≥p² we have q comparable with p, uniformly; u≥r−y=r(r−1)/(r+p−1)≫_c p and u≤r≤p. Hence Δ is comparable with p³/T_m, in particular Δ≥c' L(p). Also T_B is comparable with p and P⁺(B)≤p^(1/δ)≤T_B^(2/δ) eventually. The near-diagonal condition gives (3) of the tangent paper with h=l=1 and a fixed width constant. Its per-core reciprocal-defect tail is O(1/sqrt(K)) V_j(B) for Δ≥K≥1. First fix K, discard the bounded p where c'L(p)<K, apply (1), then let K→∞. Equivalently use the monotone lower envelope of L at constant multiples of q. For eligible terminals the preceding unconditional core bound applies as soon as Δ≥1, which holds eventually along this window. The P-version follows from p≥ρP, p²/x≤T_m and p³/T_m≥ρ³L(P) tending uniformly to infinity, with constant rescaling of the gap. The count retains every pair multiplicity.

In the terminal window (3), the unrestricted Huxley strip already covers shallower powers for comparable marked primes. The short-gap result uses the shifted-square tail into scales below that analytic strip. Marked pairs with bounded Δ, and the unrestricted signed successor comparison, remain unsettled.

The exact replay check-polynomial-core-and-marked-pairs.cjs tests the deletion inequalities and their telescoping versions, both inverse terminal identities, arbitrary nonadjacent prime choices, the growth-dyad reciprocal bounds and finite elementary symmetric-sum bounds. It includes two explicit rational centres forcing a short pair 101,103 below a larger prime. The asymptotics rely on the analytic proof.
