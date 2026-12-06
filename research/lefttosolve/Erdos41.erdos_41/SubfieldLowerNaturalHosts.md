# Positive lower natural density hosts and independently translated packets

Let H be any subset of the positive integers with positive **lower natural density** δ, and let h≥2. For every 0<γ<2/(h²+2) there is c_*(h,γ,δ)>0 such that for each 0<c≤c_*, H contains an infinite B_h set A extending any finite B_h prefix F⊆H and avoiding any fixed finite forbidden set disjoint from F, with

    A(X) ≫ X^γ,     liminf log A(X)/log X = γ,     limsup A(X)/X^{1/h} = c.

At order three this works at every strict exponent below 2/11 for a host of arbitrarily small positive lower density, without uniform interval-density or residue assumptions. Full spatial profiles and global maximality can fail for this class of hosts as in the preceding notes. The strict exponent leaves room for a fixed finite number of packet scales.

## Finite simultaneous shift lemma

Take a finite nonempty old B_h set in [0,R] and a quadratic-field moment row with p²≥R, b=hp and full moments split as in [SubfieldMomentGrowth.md](SubfieldMomentGrowth.md). Let v(a)=ℓ(a)+L H₀(a), with ℓ(a)=c_h+b e_h below V=(b+1)p, and H₀(a) the high positional encoding of the first h−1 field moments. In this construction omit the former common tag; the packet translations provide their own tags. Choose a prime L in [Kp²,2Kp²] for a fixed constant K chosen below. Partition the selected parameters into m packets, where m is bounded independently of p. Suppose all v(a) in packet j are at most a known E_j, and E_j/L→∞ uniformly. Choose independent integer translations D_j uniformly in [E_j,B E_j], with B fixed sufficiently large compared to 1/δ.

For any fixed point of packet j, its possible translated locations contain [2E_j,B E_j] and the number of translations is at most BE_j+1. The lower natural density bound |H∩[0,Y]|≥(δ/2)Y for all sufficiently large Y gives survival probability at least δ/4 by taking B sufficiently large (for example B≥16/δ). Thus probability at least δ/8 that packet j retains at least a δ/8 fraction of its vertices, by the bound 0≤fraction≤1. These events depend on separate translations, so have joint probability at least (δ/8)^m. Deleting a fixed finite forbidden list from H does not affect its lower density.

We require also that no two distinct packet-count vectors n,n′, having nonnegative entries and totals at most h, produce residues Σ(n_j−n′_j)D_j mod L within cyclic distance h max(V,R) of zero. For each vector difference choose a nonzero entry. Conditional on the other shifts, multiplication by that entry permutes residues modulo the prime L for sufficiently large p. Every residue of the corresponding D_j has probability at most (1+o(1))/L since E_j/L→∞. A union bound over finitely many vector differences bounds failure by C_{h,m} h max(V,R)/L, with a harmless vanishing relative error. Since V≤(h+1)p² and R≤p², choose K large in terms of h,m,δ so this is below half of (δ/8)^m. The host events and the residue condition therefore admit a simultaneous choice, even though they need not be independent.

In an h-term equality of the translated old and new sites, reduce modulo L. The two residual contributions from all old terms and the low field payloads lie between 0 and h max(V,R). Therefore the packet-count vectors must agree. Subtract the common translation sums. For the undisplaced sums the entire residual is below L, so the high sums agree. Since base hp prevents carries in each high digit, the fresh field parameters on both sides now have the same first h−1 moment sums. If their common size r<h, these identify the parameters via Newton's identities up to r, including any zero parameters. Old terms are then unique by padding. If r=h, the equality of low payload sums gives both components of the h-th moment as well, finishing the same proof. The argument also rules out coincidences between different packet sites by padding to h. Consequently any selected host points from the shifted packets adjoin to a B_h set.

## Packets providing the prescribed growth

At any sufficiently late stage let n be the old size and R its maximum, with n comparable to R^{1/h} as ensured by the terminal dense packet. Put D₀=ceil(n^{1/γ}); include D₀ in every E_j bound, so no new point lies below D₀. If a shifted vertex equals D₀, at most one does, which leaves the bottleneck unchanged.

First assume 1/h²<γ<γ₀=2/(h²+2), and let p be a prime comparable to √R with p²≥R. Then n is comparable to p^a with a=2/h, and D₀=o(p^{2h}). Partition the subfield line j=0 into finitely many successive i-ranges ending at floor(p^u), with u ascending to 1. For h>2 choose a mesh starting just above a so that for successive exponents (starting with u_old=a)

    u_old > γ(h+u_next).

This is possible because a>γ(h+a) and (1−γ)u−γh increases with u. For example use equal steps no larger than half the initial positive margin divided by γ, shortening the last as needed. Include i=0 in the first packet and take all p points by the last. Each packet ending at exponent u contains a number of points comparable to p^u, after omitting smaller previous powers; its original maximum is O_h,K(p^{h+u}). For h=2, a=1 already, and one subfield packet with exponent 1 suffices because 1>γ(h+1).

For j>0 use all i in packets of successive j-ranges ending at floor(p^v), with v increasing from just above 0 to 1. These packets contain a number comparable to p^{1+v}; their original maxima are O_h,K(p^{2h−1+v}). Choose a sufficiently fine fixed mesh so

    1+v_old > γ(2h−1+v_next)

starting at v_old=0. Such a mesh exists because γ<γ₀≤1/(2h−1). At the last endpoint take all j through p−1. In the transition from the final subfield packet the available size is order p, exactly the initial v_old=0 budget.

For each packet take E_j to be the maximum of D₀ and a fixed explicit constant times the indicated upper power of p, large enough to contain all undisplaced points. The delayed packet lies entirely below (B+1)E_j. These upper bounds are nondecreasing up to a single common constant. At every height below the next such endpoint, all previously completed packets, or the old row, therefore already furnish the required X^γ lower bound. Indeed for the part controlled by D₀ use n, and otherwise the displayed mesh inequalities pay the next height with the preceding cardinality. A host fraction bounded below in every packet suffices. The last packet holds a positive multiple of p² points below C p^{2h}; the upper bound on all h-term sum cardinalities forces its occupied endpoint also to be ≥c′p^{2h}.

When 0<γ≤1/h² choose instead p² comparable to R^α with 1/(h²γ)<α<2/(h(h+1)γ). As before D₀=o(p^{2h}), p^{h+1}=o(D₀), and D₀≫L. Only two packets are needed: the full subfield, of size p and undisplaced height O(p^{h+1}), and the entire remaining row, of size p²−p and height O(p^{2h}). Put their E_j at order D₀ and p^{2h}, respectively. The old set covers the first admission at height O(D₀), and the recovered subfield already supplies order p sites, enough for the rest of the stage since 2hγ≤1.

In both constructions the number of packets is fixed before choosing K. The size scales E_j include the resulting constant K, and E_j/L→∞ as required. Since D₀≫R all fresh points lie beyond the prescribed prefix.

## Exact peak and bottleneck

Let N(X) be the count from all available new host sites at a stage, and W=max_X N(X)/X^{1/h} over X≥1. The positive terminal fraction and its endpoint O(p^{2h}) give W≥c_*(h,γ,δ)>0 uniformly. Ordinary B_h triple-counting, or h-term counting in general, gives W≤C_h. Retain new points in increasing order using the increments of floor((c/W)k), so every initial count is multiplied by c/W up to one. This preserves all lower packet estimates to within a constant. In particular the retained endpoint remains a dense seed of size comparable to its height to power 1/h. The maximum new normalized ratio is c+o(1); at every nonempty new prefix the old contribution is at most n/D₀^{1/h}=o(1). Before any admission the old ratio only decreases. Hence the global upper limit is exactly c. At D₀ the number of points is n+O(1), and n/D₀^γ→1. This gives the matching lower logarithmic exponent. The proof uses only positive lower natural density of the host.
