# Diagonal-free gap spectrum at the full arithmetic scale

Written partial theorem; not a Lean kernel certificate. This supplements JointArithmeticBinEnergy.md, rather than replacing its anchor-plus-single-late-value entropy theorem. The new observable is the signed gap of two **distinct** vertices in the same physical bin, convolved with an independently chosen old anchor. Keeping the diagonal out before taking the square gives a full-scale pointwise packing and a second spectral moment, with no upper restriction of order H^(2/3) on the projection modulus.

## Exact finite theorem

Let P be a nonempty subset of a B3 integer set in [0,H), p=|P|, and let there be a finite family of mutually disjoint later groups Q_j, also disjoint from P. Partition each Q_j into bins B_jb of diameter <H. Write n_j=|Q_j|>0. Choose a common projection pi into a finite abelian group G of size R:

* residues modulo 1<=R<=H, d=1;
* for H a power of two, a selection of digit positions in [0,log2 H), with s maximal contiguous runs, coordinatewise residues in the respective digit alphabets, R the product of their sizes, d=3^s.

Let u count projected anchors, v_jb count projected bin vertices, alpha=u/p, and let tilde denote reflection. All convolutions are counting convolutions. Define the nonnegative measure

    D_j = n_j^(-2) [sum_b v_jb * tilde(v_jb) - n_j delta_0],
    g_j = alpha * D_j.

The subtracted term is exactly the identical-vertex diagonal, even when other distinct vertices share projected digits. Thus D_j is the subprobability law of the projected difference of two independent uniformly sampled Q_j vertices, restricted to distinct vertices in the same bin. g_j includes an independent uniform anchor.

For every r in G,

    p sum_j n_j^2 g_j(r) <= C := d (floor(3H/R)+1).       (1)

Indeed the records counted on the left are (x,y,z), x in P, distinct y,z in one bin of one later group, with pi(x)+pi(y)-pi(z)=r. The actual integers w=x+y-z lie in (-H,2H) and are globally distinct. Equality of two such integers gives x+y+z'=x'+y'+z; B3 and disjointness identify the sole old anchor, then the remaining positive and negative later vertices since y!=z. The actual projection of w equals r for residues, or differs by one of at most d carry vectors in {-1,0,1}^s for digit runs (Euclidean low remainders of x+y-z). Each fiber in [-H,2H) has at most floor(3H/R)+1 integers, by periodicity. This gives (1), irrespective of how the bins or their groups were chosen.

For any nonnegative test function phi on G, possibly chosen after observing the whole row,

    p sum_j n_j^2 sum_r phi(r) g_j(r) <= C sum_r phi(r).   (2)

More generally phi_j may vary with j on the left if the right uses sum_r max_j phi_j(r). In particular, when all groups select a common arithmetic target set of small size, it is the size of that set, not the entire alphabet, that controls their collective mass.

## Full-scale grid square function

Suppose a hypothetical infinite increasing B3 row satisfies a n^3<=f(n)<=D n^3 eventually for fixed a,D>0. Use the same grid as JointArithmeticBinEnergy: k in [K,2K), t in [L,2L], L tending to infinity and L<=K/4, N=2^k, n=N/2, h=8^(-t), H=h N^3. At each distinct H choose any common adaptive projection as above, now with the entire range 1<=R<=H, without the former factor 2^(-4L) restriction. The anchors P=A intersect [0,H) have p>=c_D H^(1/3) and are below the participating rank shells [N/2,N). Partition each such shell by the integer bins [bH,(b+1)H). Distinct shells at a common H are disjoint.

Let g_kt be the measure just defined, and put F_kt(r)=(R/d) h^(-2/3) g_kt(r). At any fixed H, the identity h^(-2/3)/n^2=4/H^(2/3), together with (1), gives the stronger pointwise statement

    sum_(k,t): fixed H F_kt(r)
       <= 4RC/(d p H^(2/3)) <= 16/c_D.                    (3)

In particular the normalized mean of any common residue test function is O_D(1/L) times its uniform mean: sum (3) over r weighted by that test function, divide by R, then average over the O(K) distinct H and K(L+1) pairs. This holds uniformly for adaptive common tests, including arbitrary residue subsets. For group-specific tests the upper bound instead uses the uniform mean of the pointwise maximum at each H. No independence of digits or physical bins is needed.

Since F_kt>=0, for every fixed real j>=1 we have sum F_kt(r)^j <= (sum F_kt(r))^j at fixed H. Consequently

    E_(k,t) [ (1/R) sum_r F_kt(r)^j ] <= O_(D,j)(1/L).   (4)

For j=2, write the unnormalized Fourier transform on G using its characters. Parseval and the exact removed diagonal give

    E_(k,t) [ h^(-4/3)/d^2
         sum_chi |alpha_hat(chi)|^2
           |sum_b |v_ktb_hat(chi)|^2/n^2 - 1/n|^2 ]
       <= O_D(1/L).                                      (5)

In particular (5) controls all frequencies together, including the zero frequency, for moduli up to H itself. The diagonal is subtracted **inside** the square; estimating it by a separate positive term would unnecessarily limit the range of the arithmetic alphabet. For residue maps there is no carry loss. For digit projections d=3^s is the explicit cost of the possible carries, not an assumption of their independence. The proof works unchanged for finite prefixes containing the stated anchors and rank shells.

A further consequence of (3): if S,T subsets of the selected group are common at a fixed H, alpha(S)>=eta, and D_kt places mass m_kt on T, then g_kt(S+T)>=eta m_kt, and

    sum_(k,t): fixed H h^(-2/3) m_kt
       <= (16/c_D) d |S+T|/(eta R).                       (6)

This also works with shell-dependent T_kt by replacing S+T by the union of S+T_kt at that H. Thus collectively near-saturating distinct-pair gap measures cannot concentrate on arithmetic sets with small sumset with the old-anchor support. If sigma=D_kt(G)>0, (3) also gives the conditional law g_kt/sigma maximum atom at most (16/c_D) d/(R h^(-2/3) sigma). The corresponding min-entropy bound is useful only when sigma is not too small.

## Scope, tests and audit

The exact finite regression verify_diagonal_free_gap_spectrum.js at a4e15d2b7ab2704629073e693140523ceb7b5cc5 passed 29 B3 rows, 3175 configurations (1929 nonempty, 1566 with R>H^(2/3)), 28876 signed labels and carry checks, 17221 capacity cells, 3175 quadratic inequalities, and 11505 exact order-two character checks. All tested convolutions were independently formed from the projected difference histogram and from direct signed labels. These are regression checks, not kernel verification.

Read the latest worker STATE, compared the 12 intervening commits since 469994819f69061b7f5f44c32a01505126e6884e, and inspected prior adaptive joint energy, scattered digit information, double-scale gaps, residue-profile graft, marked recurrence, stationary tangents, Sidon countermodel, affine incidence, and the new prescribed-growth construction. The prime-averaged graft improvement was already present in ResidueProfileGraft.md and was not duplicated. Historical inventory capped at 300 changed files in the broader comparison; novelty is relative to the inspected inventory, not a literature priority claim.

The official desk still lists the unrestricted root open, zero active agents. Re-read the four completed depth15 ranges, local opening, independent replay and kernel-witness receipts: 38690 seeds and 5435374809 visits, consistent source/binary hashes, all five original hosted jobs successful. Independent strict replay reports 2884997469 visits and zero strict terminal rows; the positive witness has the pinned successful kernel receipt. No new exhaustive search or promotion of the numeric global lower bound to kernel status occurred.

Latest primitive-quartic receipt for source e026b6592d9e33a76c1fa3f6a113ff5d2c85248a shows the orientation proof now compiles but the pipeline rejected two modules for unused-simp warnings; their current source already contains concurrent warning cleanups. No fresh validation of those cleanups claimed, and no duplicate repair made.

No general argument forces enough common arithmetic concentration of the distinct-pair gap laws, or lower bounds their normalized masses on the necessary grid. The unrestricted root remains open. No upstream root submission or reassignment.
