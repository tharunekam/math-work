# Weighted prime-group certificates with adversarial cofactor phases

December 9, 2026. Written mathematics; no Lean or stock verdict. This is a restricted random-prime-phase theorem, not the unrestricted matching conjecture.

## Abstract compression lemma

Let P>=2 and R>=1 be integers, I a common interval of W<=P^2 integer slots, and let the distinct prime labels p belong to (P,2P]. Independently choose a uniform residue c_p modulo each p. A group p may have at most R rows, all its sites lying in I and in the class c_p. Row sets may be chosen adversarially after observing ALL c_p. Assume a deterministic within-group quota: for every nonempty subset of r rows of that group its union has at least H r sites, where H>=6 is an integer. There is no independence assumption on row choices.

Write B=1+floor(log_2 R), f=48B/H. Let a bad event be the existence of any such collection violating Hall, including a subset of any admissible collection. Then

    Pr(bad) <= sum_{h=floor(H/(4B))+1}^{N_p}
        binom(W,t_h) binom(t_h,2)^h/(P^h h!),
    t_h=min(W,floor(f h)),

where N_p is the number of available prime labels. If t_h<2 the term is zero. This bound is uniform over all row choices.

Proof. In a deficient subcollection let m be its total number of rows and s<m the union size. For each nonempty prime group let r_p be its row count and U_p its union. Put rmax=max r_p. The quota implies s>=H rmax. Divide groups by dyadic intervals [r0,2r0), r0=1,2,4,... . At least one bin contains at least m/B rows. Write g for its number of groups. Since its row count is strictly less than 2r0 g, we have

    s < m <= B sum_{p in bin} r_p < 2B r0 g,
    g > H/(2B).

In the original union choose sites independently with probability 6/L, where L=H r0>=6. Every U_p in the bin has at least L sites. Its probability of fewer than two sampled sites is bounded by the same probability for L independent trials, which is at most e^(-6)+6e^(-5)<1/8 (also valid at L=6). Let Z count these bad groups and T be the sampled sites. The expectation of H|T|+48B Z is less than 12Bg+6Bg=18Bg. Therefore some outcome has cost strictly below 24Bg, so |T|<24Bg/H and Z<g/2. This cost also admits deterministic conditional expectations using rational arithmetic. Choose h=ceil(g/2) good groups. They each have two distinct T-sites in their prescribed prime residue. We have h>H/(4B), and |T|<=floor(48Bh/H). Enlarge T inside I to exactly t_h sites.

For fixed T define C_p(T) as the number of residues modulo p containing at least two T-sites. Each unordered pair of distinct sites has a nonzero difference less than P^2, hence cannot be divisible by two distinct primes larger than P. Each counted residue has at least one such pair, and distinct residues of a given p have disjoint witnessing pairs. Consequently sum_p C_p(T)<=binom(t_h,2). Independence gives, by summing over h-element prime subsets, probability of at least h compatible prime phases <= (sum_p C_p(T)/P)^h/h!. This elementary symmetric sum bound follows by expanding the h-th power and retaining ordered tuples of distinct primes. Sum over T of size t_h and over h. This proves the assertion, even for row sets selected after seeing phases.

## Uniform polynomial confidence

Let N>=2P and W<=P^2, and choose H>=ceil(192(A+1) B log(2N)) for fixed A>0. Then the bad probability is <=N^(-A). Indeed f<=1/(4 log(2N)), binom(W,t)<= (eW)^t, h! >= (h/e)^h, and h<=N_p<=P. Each nonzero term is at most

    [(eW)^f e f^2 h/(2P)]^h <= (1/4)^h.

For the last inequality, log W<=2log N, hence (eW)^f<=e, and f<=1/(4log 4). Thus the base is <=e^2/(32(log 4)^2)<1/4. Sum the geometric series from h>H/(4B)>=48(A+1)log(2N). This is smaller than N^(-A). The proof does not enumerate possible cofactor phases or progressions.

## Arithmetic application with arbitrary cofactor residues

Take all or any subset of directions d=ap with p prime in (P,2P], 1<=a<=R<P. These directions are distinct across groups by unique large prime factor. For each p independently choose c_p uniformly modulo p. For each d choose any residue modulo d reducing to c_p modulo p, possibly as an arbitrary function of the whole prime-phase vector. In a common interval of W consecutive slots let the row consist of ALL sites with that chosen residue modulo d. Then conditional on the existing written arbitrary-residue matching bound in UniformFourThirds.md (immutable commit f0e0b7f845c8ac9f6a5477f10f12046a908910ab), there exists an absolute C such that the following suffices:

    F_R=ceil(C R^(4/3)), W=2P H F_R,
    H=ceil(192(A+1) B log(2N)), N>=2PR,
    2H F_R <= P.

Split W into H consecutive subwindows of 2P F_R sites. In each, the sites of prime class c_p form at least F_R consecutive quotient indices when written x=c_p+p y, since p<=2P. Each row becomes one arbitrary residue class modulo a in y. The cited written theorem matches all chosen a's in each subwindow, uniformly over quotient offsets and residues, so the union of r rows in one prime group has >=H r sites. The abstract theorem now applies simultaneously to all adversarial cofactor residues. The dependency is the arbitrary-residue clause of that written proof, not the true-multiple-only logarithmic endpoint. No new verification of that analytic theorem is claimed.

An unconditional elementary alternative uses F_R=R^2: each class modulo a<=R has at least R sites in R^2 consecutive quotient slots; greedy matching works. This replaces R^(4/3) by R^2 in the stated W and size condition. All remaining steps of the abstract theorem are elementary and independent of prior analytic bounds.

For R=P^gamma with fixed 0<gamma<3/4 and N=2PR, the first (written-input) conclusion has W=O_A(P R^(4/3) log^2(2N)) <= P^2 for sufficiently large P, i.e. W=O_A(N R^(1/3) log^2(2N)). This is strictly sub-four-thirds in N for every fixed gamma<3/4. The elementary alternative works for gamma<1/2. In particular, for a fixed alpha>4/7 and alpha<1, dyadically allocate disjoint windows to primes p>=n^alpha, using R=floor(n/P) in each band (and at most 2n for N, or simply N=2n). The condition 2H F_R<=P follows with polynomial slack for large n because R<=O(n^(1-alpha)) and alpha>4(1-alpha)/3. The disjoint widths sum to O_A(n^(4/3-alpha/3) log^3(2n)), or O_A(n^(4/3-alpha/3) log^2(2n)) by geometric summation over P (the widths are O_A(n^(4/3) P^(-1/3) log^2(2n))). Union bound over O(log n) bands with confidence exponent A+2 gives overall failure <=n^(-A). For primes near the first cutoff, take a dyadic band with P>=n^alpha/2. Independent uniform prime residues remain uniform after deterministic window shifts. All cofactor phases may still depend on the whole vector. If the rows are genuine multiples in a common globally shifted window, CRT supplies the uniform prime phases, but the result is stronger in that arbitrary compatible cofactor phases are allowed. It does not claim worst-case prime phases and does not supersede the previous typical-shift signature theorem for genuine multiples.

## Relation to the earlier work

TwoHitSiteCompression.md gives a probability theorem for fixed R using one k-site row per group and a certificate cost proportional to Rg/k. Here we use a simultaneous matching quota inside each group, and a dyadic row-count bin to replace this cost by O(Bg/H), even when R grows polynomially. The new compression estimate is independent of Fourier analysis. The stronger arithmetic application explicitly depends on the earlier written four-thirds bound. Neither the full cash root nor the unrestricted modular child follows. The deterministic pair-capacity barrier for adversarial prime phases remains.

The companion exact finite checker is check_weighted_prime_groups.py. The finite audit tests compression and exact probability/capacity identities, not the asymptotic theorem or Lean acceptance.
