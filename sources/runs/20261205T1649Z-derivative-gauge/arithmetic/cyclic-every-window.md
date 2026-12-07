# Near-linear mass of cyclic patterns in every signed Euler window

Let R_H be the ordinary Euler prefix through H, m its marked squarefree integer, G_H=gcd(m,φ(m)), and X the infinite random Euler product. Fix 0<x<1 and a bounded interval I of positive length. For some integer K=K(x), c=c(x,I)>0 and every sufficiently large H,

    P(G_H=1, R_H∈x+I/H, X∈x+I/H) ≥ c/[H(log H)^(K+2)].           (1)

For x=3/4 one can take K=6. In either signed window at 3/4 an upper bound O(H^(−1−ε)) for the whole G_H=1 sector is therefore false for each ε>0. The logarithmic loss allows normalized mass to tend to zero; (1) does not establish a positive derivative. It upgrades individual cyclic approximants at infinitely many cutoffs to collective weight at every sufficiently large cutoff. The denominator here equals m. The unrestricted tree mechanism is from every-window-lower-bound.md.

## Input on available primes

Fix a=.59, b=.995 and 0<ρ<x. Take ρ=.72 when x=3/4. A prime chosen after a cyclic support S preserves cyclicity if it is larger than its members and avoids 1 modulo every s∈S. A single preparation step below also uses the fact that no two odd primes in [U,2U] divide one another minus one.

There are arbitrarily large finite cyclic sets S₀ of primes above any given starting prime with ratios r₀=∏(1−1/s) strictly above and arbitrarily close to x. Indeed, the construction in 18458fb14fa81f467a01dcb57fab314a21fe13d3 gives a divergent harmonic cyclic prime supply, starting as far out as desired. Greedily accepting its primes when the product stays strictly above x produces infinitely many rejections; at a rejection p the current ratio r satisfies 0<r−x≤1/p. This reasoning holds for irrational and attained x as well. Fix a core S₀ at one such rejection. Its permissible reduced residue classes have density

    δ₀ = ∏_{s∈S₀}(1−1/(s−1)) = r₀ ∏_{s∈S₀}(1−1/(s−1)²).

By starting with sufficiently large primes the last product is arbitrarily close to 1 uniformly in S₀. Choose the core so δ₀>ρ and 100 log(r₀/x)<δ₀−ρ. This is possible by the preceding construction, first increasing the minimum prime, then making r₀−x small. Once fixed, its modulus is constant.

If a later cyclic set has ratio r≥t, t=x+O_I(1/H), then Σ_{s∈S\S₀}1/(s−1)≤2log(r₀/t). Consider an interval with left endpoint comparable to Q and length cQ^v≤V≤O(Q), v≥a, for fixed c>0. The admissible core classes contribute (δ₀+o(1))V/log Q uniformly as Q→∞. This is the prime number theorem in short intervals with fixed modulus and 7/12+ε<a. See J. Thorner and A. Zaman, Refinements to the prime number theorem for arithmetic progressions, Math. Z. 306 (2024), Theorem 1.1 and its Hoheisel specialization, https://doi.org/10.1007/s00209-023-03414-3.

For each additional s≤Q^η with η<v, Brun–Titchmarsh gives at most 2V/((s−1)log(V/s)) forbidden primes. Their fraction relative to V/log Q is thus at most (2/(v−η)+o(1))·2log(r₀/t). We only use v−η≥.15; the chosen margin suffices. Any O(1+log Q) exceptional previous factors larger than Q^.05 cost O((1+log Q)(V/Q^.05+1))=o(V/log Q). These estimates guarantee at least ρV/log Q permissible primes when the stated small-modulus or small-count conditions hold. The constants and onset thresholds may depend on the fixed core.

## Preparing a sparse enough starting state

A fixed core's own initial target parameter need not exceed its theorem threshold. Nor may an arbitrary later cyclic prefix be assumed to have O(log Q) prime factors. We prepare a starting state beyond the threshold with the following finite construction, carried out with target x before perturbing it to t.

Continue the same greedy cyclic supply until a rejection with Q₀=r₁/(r₁−x) arbitrarily large; use its current support S₁. Its individual primes are all <Q₀, and its additional reciprocal budget is ≤2log(r₀/x). Put U=Q₀^40 and B=log(r₁/x)~1/Q₀. Obtain two sets of k=floor(1.07 U B) available primes, one in [U,1.01U] and one in [1.14U,1.15U]. Their old constraints have moduli ≤Q₀=U^.025 and the fixed core. The preceding fixed-core and Brun–Titchmarsh estimates with intervals of length .01U leave ≫_x U/log U candidates in both ranges. This dominates k. All the new primes coexist cyclically since they belong to [U,2U].

Using all k low primes gives a sum of logarithmic decrements greater than B, while using the k high primes gives a sum below B−1/U for large Q₀. Indeed each decrement is 1/p+O(U^(−2)), 1.07/1.01>1, 1.07/1.14<1 and UB→∞. Swap the low primes for the high ones one at a time. The remaining logarithmic gap from x increases at each swap by at most .14/U for large U. Stop when it first exceeds .53/U. The resulting fixed cyclic support S₂ has gap in (.53/U,.67/U], and thus its target Q=r/(r−x)=1/(1−exp(−gap)) is in [1.45U,1.92U] for large U. Intermediate trial patterns need not have ratio above x; only the chosen S₂ is used.

Choose one next prime in [Q+Q^.60,Q+2Q^.60]. It belongs to (1.4U,2U), so none of the entire newly chosen batch can block it, and it exceeds every batch member. All the old moduli from S₁ were ≤U^.025. There is a permissible prime by the same estimates. After adding it the new target Q'=Q(p−1)/(p−Q) is ≍Q^1.40. Hence all the batch primes are ≤(Q')^.74. For the next 40 steps choose one permissible p between Q+Q^.90 and Q+2Q^.90 with the current Q. The earlier S₁ and batch exclusions are now controlled by Brun–Titchmarsh with η=.74 and exponent .90; all postbatch marks from these 41 steps are bounded in number, and any exceeding Q^.74 give a negligible trivial count. Ascending support and ratio >x are preserved. Each step increases the target to at least Q^1.09 if the initial U was sufficiently large. Since 1.39·1.09^40>25, in the resulting state all primes of S₁ and of its entire batch are <Q^.045, leaving strict slack below Q^.05. Every other noncore prime is one of the 41 individual corrections.

We can take U arbitrarily large after fixing the core, so all uniform prime estimates used above and below apply. The resulting finite starting state has a fixed strictly positive gap from x, with all marked primes strictly below its target Q. As t=x+O_I(1/H) tends to x, these strict inequalities persist, including the small-modulus slack. Its fixed odds product is positive. During the next tree steps the target always increases by at least a factor 2. The number of additional dynamically selected marks at a node is therefore O(1+log Q), independently of tree depth. This verifies the small-modulus and small-count conditions uniformly in all descendants.

## Branching and the actual H-cutoff

Let t be the midpoint of x+I/H, δ=|I|/(8H), and L=log(1/δ). At a node put r=R_S, g=r−t>δ, Q=r/g and ℓ=log(1/g). Adding p>Q changes the gap to gₚ=g(p−Q)/p. Fix B_I>max(4,40/|I|).

If δ<g^(2−a), branch using every permissible prime B_I Q^a≤p−Q≤Q^b. Then gₚ≥(B_I/2)g^(2−a)>max(δ,2/H) for large Q, since r≤1. The next target Q(p−1)/(p−Q) exceeds p and doubles. If δ≥g^(2−a), take as terminal every permissible prime putting gₚ in [δ/8,δ/4]. Those primes form an interval of length ≍ Qδ/g at ordinates comparable to Q; its length is at least c_x Q^a by the stopping condition. Their total odds are ≥c_x δ/(gL). The initial gap is fixed up to a vanishing perturbation; after any nonterminal step g>2/H. Consequently Q≤H/2 at every node for H large, so all branch primes p<2Q and all terminal primes p≤4Q/3 lie below H.

Choose an integer K with ρ∫_a^b(2−v)^K dv>1. At ρ=.72, K=6 suffices since .72((1.41)^7−(1.005)^7)/7>1.03. At each branching node the uniform permissible prime estimate implies

    Σ_{p branches} (g/gₚ)(ℓₚ/ℓ)^K/(p−1) ≥ 1.

In detail write v=p−Q. Here g/[gₚ(p−1)]=(1+o(1))/v and ℓₚ/ℓ=2−log v/log Q+o(1), uniformly. For B_I Q^a≤V≤Q^b the count of permissible primes in (Q,Q+V] is ≥ρV/log Q. Partial summation against the decreasing kernel (2−log v/log Q)^K/v gives a liminf ≥ρ∫_a^b(2−s)^K ds. The lower-endpoint subtraction is O(1/log Q) by the unrestricted short-interval PNT. All estimates remain uniform in the node; the strict integral margin allows choosing the preparation beyond one threshold. The terminal interval uses precisely the same core and extra-factor sieve.

The tree is finite since every nonterminal step halves the gap at least. Backward induction using the last inequality and the terminal odds bound gives a total product of continuation odds at least c(δ/g)ℓ^K/L^(K+1) at each node. The fixed starting state yields total terminal odds ≫_{x,I}δ/L^(K+1). Complete terminal supports are distinct by their increasing prime order. Impose precisely those markings and no others through H³. Their disjoint probabilities are their odds products times ∏_{p≤H³}(1−1/p)≍1/L. Each has G_H=1 and R_H in [t+δ/8,t+δ/4]. Independently the remaining ratio loss has mean ≤Σ_{p>H³}p^(−2)≪H^(−3), and exceeds δ with probability o(1). Thus R_H and X both lie strictly inside x+I/H with the mass stated in (1).