# Entropy of order above one and probability of complete coverage

Consider the ordinary random primorial sieve on H consecutive sites. Every prime chooses, independently, a uniformly random residue class for deletion. Write B=H/log H and L=log H. The probability that **every site has been deleted by cutoff H** satisfies

    −log Pr(empty at H) ≪ H (log L)^3/L² = o(B).

More generally the same bound holds at each cutoff X in [C H(log L)^2/L,H] for a sufficiently large absolute C. The implicit constant is uniform. A fortiori it holds for observations after H. Translation of the interval simply translates all uniform row residues.

For each fixed order η>1, the Rényi entropy of the labelled surviving set is consequently o(B). This holds even for an arbitrarily long finite sequence of joint observations whose earliest time is at least the stated X, since the all-empty history has the same lower probability. At the square cutoff, combining this theorem with SHARP-PHASE-MASS.md and PRIMORIAL-ENTROPY.md gives all three regimes. For 0≤η<1 the entropy is K log 2+o(K), for η=1 it is (exp(−γ)log 2+o(1))B, and for 1<η≤∞ it is o(B). Here K is the maximum cardinality of an admissible subset of the H sites. The logarithms are natural.

## Cheap initial residues with few survivors

Translate to [1,H]. Put w=H/L³, l=L⁵ and z=exp(L/(10 log L)); use integer prime cutoffs. For all large H one has l<z<w. Fix residue zero at p≤l and z<p≤w, and choose all rows in (l,z] randomly. Any surviving nonsmooth n must be a prime >w. Indeed, for a prime factor p>z to survive one needs p>w. Then n/p≤L³; if n/p>1 it has a small prime factor ≤l whose zero row deletes n. Primes ≤w without a factor above z are already in the smooth-number count. For every fixed prime n>w, its probability of surviving the random rows is ∏_{l<p≤z}(1−1/p)≪ log l/log z. The prime number theorem upper bound on π(H) gives a fixed choice with at most

    T ≪ H (log L)^2/L²

surviving sites. For the smooth remainder put s=1−1/log z. The number of z-smooth n≤H is ≤H^s∏_{p≤z}(1−p^(−s))⁻¹. Since p^(1−s)≤e and the sum of p^(−2s) is bounded, the logarithm of the Euler product is ≤e log log z+O(1). Thus the remainder is ≤H L^(−10+e+o(1)). Matching this one entire through-w phase in the actual random CRT costs at most exp(O(w)) in inverse probability. All rows between w and the reserve only reduce its stock.

## A reserve estimate allowing residue collisions

Suppose M sites remain, and a random row has p equally probable residues. Let d_p be the largest size of a site class modulo p, or 1 if M=0. Augment the experiment with an independent choice of an index in {1,…,d_p}. In every residue class order its sites and credit the indexed member when it exists. Each of the M sites gets credited with the same probability a_p=1/(pd_p). A credit always represents an actual deletion. Different prime rows produce independent credits when evaluated on the same original M labels.

Let λ=Σ_p a_p, β=max_p a_p. If λ>(M−1)β, one lower bound for the chance all labels get hit is

    ∏_p(1−M a_p) · ∏_{i=0}^{M−1}(λ−iβ).

In fact, for an ordered injection assigning one distinct row to each label, require those exact credits, and no credit from the remaining rows. These events for different injections are disjoint. Their sum is at least ∏_p(1−M a_p) times the ordered-injection weight ∑∏a_p. After i choices the available total row weight is at least λ−iβ. The separate checker exhausts both ordinary and augmented microstates, and compares the exact ordered-injection count. If M=0 coverage is automatic.

Use the primes X/2<p≤X for the reserve. On H consecutive integer sites, d_p≤1+H/p, hence a_p≥1/(p+H)≥1/(2H). For uniformity, one may thin further to give *every* site exactly 1/(2H) credit probability per row, independently of the residue assignment, because all unthinned a_p are at least this value. Thus λ≈X/(H log X) up to absolute factors, and β=1/(2H). If C is sufficiently large, the reserve has at least 2T rows for every stated X. For M≤T, every factor λ−iβ is then ≥λ/2. The missed-credit product is ≥exp(−2Mλ), since Mβ=o(1). The logarithm of the inverse probability of filling the entire remaining stock is O(T log L): throughout the declared range λ is between a constant times (log L)^2/L² and a constant times 1/L. Adding O(w) gives the assertion. At X=H, the original survivors have a common parity and are pairwise incongruent modulo every reserve prime; no auxiliary thinning is needed there.

The standard inequality Ent_η≤(η/(η−1)) log(1/max-pattern-probability) for fixed η>1 gives the entropy conclusion. The same argument at η=∞ uses the definition of minimum entropy directly. Full prime-resolution timing entropy can be linear in H, even though this upper bound on all its positive orders above one continues to hold.

The fixed initial phases and the small-factor/smooth decomposition use the classical Erdős–Rankin construction; see the references to Rankin and Ford–Green–Konyagin–Maynard–Tao in the worker's Rankin prescription notes. The estimates concern the mass of a labelled event under the uniform CRT measure. They are analytic deductions supplemented by independent integer examples. No priority assertion is made for stronger published large-gap constructions or for the original random-sieve model.
