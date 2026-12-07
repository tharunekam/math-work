# Average phase-label budget, with arbitrary exceptional rows

Status: written consequence of the independent-block incidence and sifted Fourier estimates, not a Lean or stock verdict. The unrestricted prize and unrestricted modular j=3 remain open.

For an integer progression family S_d={a_d+i*d:0<=i<L}, with distinct positive d<=n, use the dyadic period bands X/2<d<=X and the designated prime p(d) (largest prime divisor <=Y=X^kappa) from PrimeScaleForIndependentBlocks.md, where kappa is sufficiently small. Rough rows have no such p and need no phase condition. In a dyadic prime bin B=[P,2P) intersected with p<=Y, let E be the enclosing sieve set (no prime factors in (min(2P,Y),Y]) and M asymptotic to X log(2P)/log(2X), with the sufficiently large constant from that note.

Choose any sets C_p of residues mod p, and call a row good if its designated phase a_d mod p belongs to C_p. Denote the weighted label mass by

    S_B = sum_{p in B} |C_p|/p.

All labels not in C_p are allowed, but count their rows as exceptions. The sets can depend on the entire configuration and on the bin. This condition is invariant under any common translation (translate each C_p accordingly).

## Local estimate

Fix 0<epsilon<1/2, and write

    theta = (1-2epsilon)/(3-epsilon).
    t = S_B^2/P,   G_B=min(1,t^theta).

For X^(3/10)<=L<=X^(2/5) even, a nonempty family of r good rows in one bin with s occupied sites satisfies

    L^3 <= C_epsilon * max(1,s/r)^3 * M * G_B.             (A)

If there are at most M*eta exceptional rows in that bin, with 0<=eta<=1, their corresponding bound (without any phase restriction) is

    L^3 <= C_epsilon * max(1,s/r)^3 * M * eta^(1-2epsilon). (B)

Here (B) applies to any nonempty subfamily of exceptional rows; s,r refer to that subfamily. As usual constants absorb a bounded range of X. These estimates hold for arbitrary signed, independently placed starts, not just actual multiples.

Proof. Write rho=r/M<=1 and sigma=max(1,s/r). The fixed moments of S(e)=sum_{h|e}1/h and B(e,f) in PrimeScaleForIndependentBlocks.md, (2), can be taken to arbitrary fixed orders. Holder with sufficiently large fixed orders gives A_0<=C_epsilon rho^(-epsilon) and sum B(e,f)<=C_epsilon r^2 rho^(-epsilon), where A_0 is the row mean of S(e). Consequently its unmarked folded estimate (3), before substituting the particular moments there, gives

    L^3 <<_epsilon sigma^3 M rho^(1-2epsilon).             (1)

The bounded-degree alternative L<<sigma also satisfies (1), since M rho^(1-2epsilon)>=r>=1. This proves (B).

For good rows put Z(u)=#{p in B:u mod p in C_p}. A row whose step is not divisible by p hits any one class at most ceil(L/p) times; a row divisible by p contributes at most L irrespective of the number of classes. The sieve bound for p-divisible periods is O(M/p). Since p<=Y<L, summing gives the sharpened form of (4):

    sum_{e in D} sum_{u in S_e} Z(u) << M L S_B.          (2)

This bound does not use max |C_p|. The mass may be small; in a nonempty bin rho<<S_B by counting rows with their designated prime using the same sieve bound.

Repeat the high-degree and true-fibre pruning in the independent-block note with degree H=L/(K sigma), choosing the fixed K large. Markov in (2) leaves a fixed positive fraction of incidences at sites with Z(u)<=C S_B/rho. At such a site there are at most that many designated pairs (p,a). At least half its incident rows are in classes of size >= h rho/(2 C S_B), where h is its degree. If H rho/S_B is below a sufficiently large constant we have L<<sigma S_B/rho. Otherwise the same marked midpoint construction yields at least c rho r L^3/(sigma S_B) paths with the left and middle row having the same designated pair. The original two-site multiplicity is bounded by C A_0 after the same pruning. In particular, no phase averaging over starts is used.

For each p fold by T_p=p ceil((XL+1)/p) and use the original-site decoding and three-copy construction in that note. It yields

    rho r L^3/(sigma S_B) << A_0 sum_{p in B,a in C_p} E_{p,a}.

The individual sifted Fourier bound (6) there is uniform in a, and is unchanged by our selection of label sets. Now sum it with its actual number of labels:

    sum_{p,a} E_{p,a} << sigma^2 M^2 sum_p |C_p| [1/p^2+log^5(2L)/L]
                       << sigma^2 M^2 S_B/P.             (3)

Indeed sum |C_p|/p^2 <= S_B/P and sum |C_p| <= 2P S_B, while P^2 log^5(2L)/L is bounded for the chosen kappa and L range. Combining gives

    L^3 <<_epsilon sigma^3 M t rho^(-2-epsilon).          (4)

When t>=1, (1) proves (A). Otherwise S_B>0 and put rho_*=t^(1/(3-epsilon)). For rho<=rho_* use (1); for rho>rho_* use (4). Both give M*t^theta after cancelling sigma^3. For the bounded marked-degree alternative, in the latter regime
    (S_B/rho)^3 <= P^(3/2) t^(3/2-3/(3-epsilon))
                 <= P^(3/2) t^theta <= C M t^theta,
because the exponent difference is (1+epsilon)/(2(3-epsilon))>0 and P<=X^kappa. Thus the alternative also satisfies (A). This completes the proof.

## Global endpoint and polynomial-saving subclasses

For every period band, suppose the choices of good labels and exceptional rows obey

    sum_{P=2,4,8,...,P<=Y} (log(2P))^(1/3)
        * [G_B^(1/3) + eta_B^((1-2epsilon)/3)] <= C_0,   (5)

where empty good/exception classes contribute zero and eta_B is the exceptional count divided by M. Then there is a constant C (depending on epsilon and C_0) such that k>=C*(n/log(2n))^(1/3) suffices for distinct representatives for the entire family. To see this, repeat the Hall summation of the independent-block note with L even comparable to that length. The rows <=n/(log n)^4 contribute o(s) by the unmarked arbitrary-start bound; larger dyadic bands have X^(3/10)<=L<=X^(2/5). Every subfamily inherits the same label sets and exception-count caps. Equations (A) and (B) bound the number of its good/exceptional rows by C s (M G_B)^(1/3)/L and C s (M eta_B^(1-2epsilon))^(1/3)/L, respectively, once L exceeds each local obstruction threshold. Indeed that strict inequality forces sigma=s/r. If the threshold is zero the class is empty. The rough group has threshold O((X/log(2X))^(1/3)) by the sparse sieve estimate. Condition (5) makes the total threshold sum at each X O((X/log(2X))^(1/3)), and the dyadic X sum is geometric up to the same logarithm. With C sufficiently large, the sum of row counts is less than s for a hypothetical deficient family. Hall follows.

For example, fix A>6 and B_0>4. It suffices, uniformly in all bins, to have

    S_B <= C_1 sqrt(P)/(log(2P))^A,
    eta_B <= C_1/(log(2P))^B_0.

Choose epsilon small enough that 2 A theta>4 and B_0(1-2epsilon)>4. Then (5) converges, as log(2P) is comparable to the dyadic index. This permits all p phase classes for some primes, unlike a pointwise bound on |C_p|. For instance, unrestricted phases at up to O(P^nu) designated primes per bin with fixed nu<1/2, together with a bounded number of phases at each remaining prime, suffice: S_B=O(P^nu+1) by the bounded reciprocal-prime sum. In addition the stated small fraction of rows may have entirely unrestricted phase labels, even at the remaining primes. These are genuinely broader restrictions than the maximum-per-prime condition, but they do not cover all phases.

For one bin in which S_B<=P^(1/2-delta), eta_B<=P^(-beta) with delta,beta>0 fixed, (A),(B) give threshold O((M P^(-c))^(1/3)), c=min(2delta theta,beta(1-2epsilon))>0. This local threshold can be below X^(3/10) if parameters are large; the result still gives the sufficiency at max(X^(3/10),C*(M P^(-c))^(1/3)) for that band. In particular when P>=X^alpha with fixed alpha>0, this is a genuine polynomial saving in row length, and applies to arbitrary signed starts obeying the aggregate phase budget, even if some designated primes use every phase. No such bound is claimed for unrestricted families.

The gap lifting in FiniteModulus.md transfers the global endpoint to the corresponding restricted modular j=3 condition with b=1 by choosing a modulus >n(n-1) divisible by all primes <=n, so every designated prime phase is unchanged by the common lift. For the full modular statement the labels can occupy every class at every prime; (5) need not hold. This argument is not a proof of that statement or the near-linear prize.

## Reproduction

The accompanying check_average_phase_budget.js uses deterministic integer configurations with nonuniform phase counts, signed and separated starts, and subsets of phase labels. It checks exact incidence upper bounds, weighted label mass inequalities, original-site folding and fibre multiplicity, and the residue-energy Cauchy bound. Its finite receipt is not an asymptotic proof or native Lean verdict. The analytic sieve and Fourier estimates are imported from the earlier written manuscripts, not re-certified here.
