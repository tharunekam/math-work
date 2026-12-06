# Shannon entropy obstruction for arbitrary CRT marginal laws

Written theorem (not Lean-verified). This extends EntropyCrossoverMasks.md from support/cardinality restrictions to genuine Shannon entropy of arbitrary marginal distributions, including full-support distributions with long thin tails. It applies to an arbitrary dependent law, without a product-model hypothesis. The unrestricted Erdős 41 root remains open.

## Abstract finite-group theorem

Let G=product G_i be a finite direct product of k finite abelian groups of orders q_i>=2, Q=product q_i. Let p be any probability distribution on G, p_i its coordinate marginals, and X,Y,Z independent with law p. Let nu be the law of X+Y-Z, and suppose nu(w)<=C/Q for all w, where C>=1. All logarithms are natural. Define

    S=sum_i H(p_i), H=H(p), T=S-H,
    c_i=sum_v p_i(v)^2, a_i=max_v p_i(v),
    K=min_i max(1, log(1/a_i)-1),
    L=2S-log Q+log C.

For U a uniform subset of {1,...,k}, set f=E_U H(p_U) and d=S-2f. Then d>=0 and

    L >= d + (k-sum_i c_i) log(2)/(1+log(2)/K).              (1)

In particular this is an entropy lower bound with an additive penalty over the half-log-volume bound, even if every marginal has full support. Also each a_i<=(C/q_i)^(1/3), so for fixed C, as min q_i→infinity the penalty after d is (1-o(1))k log 2, without any growth relation between k and the q_i. The empty product is harmless and can be omitted.

### A diagonal inequality controls dependence

Write H2(p)=-log sum_x p(x)^2. For each w the event X=Z, Y=w contributes p(w) exp(-H2(p)) to nu(w). For w sampled from p, take logarithms and average:

    log Q-log C <= H+H2(p) <= 2H.

The last inequality follows from Jensen for -log. In particular L>=0 and 0<=T<=L/2. The same diagonal argument in the marginal group gives C/q_i >= a_i c_i >= a_i^3, since nu_i<=C/q_i by summing over other coordinates. This establishes the claimed marginal atom bound.

### Mask-generated law and preserved output marginals

Sample Z from p and a mask U independently and uniformly. Given Z and U, take X from p conditioned on X_U=Z_U and independently take Y from p conditioned on Y_{U^c}=Z_{U^c}. All conditional laws are defined at sampled values. Let R denote the generated law of the triple after forgetting the mask. Write P=p^tensor3 for the original independent law.

For each fixed U, the likelihood ratio is exactly 1/(p_U(Z_U) p_{U^c}(Z_{U^c})) on the generated support. Relative entropy and the chain rule therefore give

    D(R||P)=2f-I(U;X,Y,Z).

A compatible triple has precisely 2^j possible masks where j counts coordinates with X_i=Y_i=Z_i. Consequently I>= (k-E_R j) log 2. Put

    C_i=E_{V,Z_V} sum_t Pr(Z_i=t | Z_V)^2,

where V is a uniform subset of the coordinates other than i. Conditional independent sampling gives E_R j=sum_i C_i: in each mask, one of X_i,Y_i is forced to match Z_i while the other is sampled conditionally on an independent uniform subset V of the other coordinates. Thus

    D(R||P) <= 2f-(k-sum_i C_i)log 2.                         (2)

The key difference from the earlier support bound is to use the *actual output law*. Let rho be the law of W=X+Y-Z under R. For each fixed mask U, W_i=Y_i if i is in U and W_i=X_i otherwise. Both X,Y have unconditional marginal p when Z is averaged for that fixed mask, by the conditional sampling rule. Therefore rho_i=p_i for every i, whether or not rho itself has law p. Entropy subadditivity gives H(rho)<=S.

Data processing for relative entropy (the log-sum inequality applied to the fibers of the output map) and the uniform capacity bound imply

    D(R||P) >= D(rho||nu)
             >= log Q-log C-H(rho)
             >= log Q-log C-S.

Combining with (2) yields the stronger intermediate inequality

    L >= d+(k-sum_i C_i)log 2.                                (3)

The entropy deficit d is nonnegative because H(p_U)+H(p_{U^c})<=S.

### Conditional collision increase is controlled by total correlation

For any probability vectors r,s with r supported on the support of s and a=max_j s_j, we have

    D(r||s) >= max(1,log(1/a)-1) sum_j (r_j-s_j)^2.           (4)

For coefficient 1, Pinsker (or the binary log-sum proof) gives D>=||r-s||_1²/2>=||r-s||_2². For the other coefficient, apply the nonincreasing function g(t)=(t log t-t+1)/(t-1)^2 from EntropyCrossoverMasks.md, with continuous values at 0,1. For s_j>0, r_j/s_j<=1/s_j, and hence the j-th Bregman term satisfies

    s_j g(r_j/s_j) (r_j/s_j-1)^2
      >= [log(1/s_j)-1+s_j]/(1-s_j)^2 * (r_j-s_j)^2
      >= [log(1/a)-1] * (r_j-s_j)^2

whenever the latter coefficient is positive. If s_j=1 then r_j=1 on this support and that term vanishes; zero atoms are omitted. Summing the Bregman terms gives D since both vectors sum to one. This proves (4).

For each i, average (4) over r=law(Z_i|Z_V) with s=p_i. The average squared difference is C_i-c_i, and the average KL is I_i=E_V[H(p_i)-H(Z_i|Z_V)]. By conditional subadditivity, for each mask U,

    sum_{i notin U} H(Z_i|Z_U) >= H-H(p_U).

Averaging gives sum_i I_i<=S-2H+2f=2T-d. Thus

    sum_i C_i <= sum_i c_i+(2T-d)/K <= sum_i c_i+(L-d)/K.

Insert this in (3) and rearrange to obtain (1). The proof uses arbitrary dependencies, never independence of coordinates. For large min q_i the atom bound gives c_i<=a_i=o(1) and K>=max(1,(log(min q_i/C))/3-1)→infinity, yielding the asserted asymptotic penalty.

## Exact ordinary B3 application and partial components

Let F be a finite B3 set in [0,N] of size m>0. For pairwise coprime q_i, take G_i=Z/q_i Z and let p be the residue law of a uniformly selected point. If we instead condition on any subset of F of size s=delta*m>0, use the residue law of that subset. Among its s³ independent ordered records at most 2s² are improper (negative point equals a positive point). Every proper signed integer is represented at most twice, by ordinary B3 uniqueness after adding opposite negatives. Each residue modulo Q has at most floor(3N/Q)+1 integer representatives in [-N,2N]. Consequently the hypothesis holds with

    C=Q[2(floor(3N/Q)+1)/s³+2/s].

One can use the smaller actual maximum normalized signed convolution if available. This is a finite exact bound, not a claim of modular B3. If m>=c N^(1/3) and delta is bounded below, take a subsequential limiting law for fixed moduli as N→infinity. Then C<=6/(c³ delta³) (or any larger constant). For a limiting law dominated by the entire prefix law with weight delta the same capacity follows directly from positivity of convolution. Entropies are continuous on each fixed finite product group.

In particular, a compatible profinite residue law along a critical-density subsequence cannot have infinitely many pairwise coprime large moduli on which

    H(p_i) <= (1/2) log q_i + beta

for a fixed beta < (log 2)/2. Indeed choose a sufficiently large lower bound q0 so the per-coordinate penalty in (1) is strictly greater than 2 beta, apply to arbitrarily many of the qualifying moduli (all at least q0), and contradict L<=2k beta+log C. This excludes entropy concentration even when the *support* is the entire residue group; e.g. small diffuse admixtures to a low-entropy law do not automatically avoid the theorem. The same applies to any fixed positive dominated component with its own C. Unlike the earlier support-box result, the entropy deficit need not come from explicit chosen allowed sets. This is a necessary condition, not a guarantee that a critical sequence has such a residue law.

## Carry caveat

The exact preservation rho_i=p_i uses a group homomorphism (CRT). For ordinary separated digit blocks, the generated output gains a carry vector. The entropy increase caused by the carry and the possible failure of the diagonal inequality must be charged explicitly; the crude k log 3 charge can exceed the mask gain. No analogous carry-free digit Shannon theorem is claimed here.

## Reproduction and audit

verify_marginal_entropy_masks.js (commit 34806fb485016d5ff2ef718268b62b66efbc286f) checks 96 probability laws on 12 finite product-group shapes, including sparse, skew, diagonal, parity, deterministic and dependent random laws. It enumerated 1,981,248 ordered triple choices with exact integer signed convolution and posterior mask support checks, 1,808 exact diagonal-domination checks, 2,274 conditional KL comparisons, 384 generated-law mass/ambiguity/entropy checks, 768 final entropy inequalities and 224 marginal atom bounds. Logs are floating-point sanity checks; the analytic proof above, not the tests, justifies the theorem. It is not Lean-certified.

Read worker STATE, 16 intervening commits since 04781ef, latest SevenPairCompatibility and UniversalB3SubsequenceProfiles, marked recurrence, rank-loss graft, stationary tangent and scattered-digit notes, and official desk brief (open, zero active agents; prior checked constant bound is not a solution). Historical comparison from depth14 exceeded the response inventory; exhaustive branch-wide novelty is not certified. The new result is the output-marginal entropy/data-processing deduction, not the earlier hidden-mask sampler or collision-support theorem.

Reconciled the four final depth15-hosted-{0,1,2,3}.json receipts and opening progress checkpoint: 33,608,892+1,420,726,015+1,520,066,998+952,479,364+1,508,493,540=5,435,374,809 visits; contiguous [0,80), [80,9732), [9732,19385), [19385,29037), [29037,38690). Matching source and binary hashes. All five jobs of 47496292885, independent strict replay 47499924933, and positive witness 47510630714 succeeded. The positive witness receipt was read; no numerical global lower-bound kernel claim is made. Later Bose field stages receipt (source 551ec417...) has all_passed=false; repaired MixedSignedMask source exists but verification of later repairs is not established. No completed search was repeated.

Remaining exact gap: neither the root nor any existing general argument forces entropy-deficient marginal laws on infinitely many moduli. For example the universal profinite subsequence profiles note realizes uniform residue laws at selected scales (with zero lower density). We cannot turn this result into a proof of unbounded cubic budgets, nor have we constructed a positive-lower-density counterexample. No upstream root filing or new claim.
