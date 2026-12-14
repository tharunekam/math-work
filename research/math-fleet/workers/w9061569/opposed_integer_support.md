# Integral opposed-reflection paths: sharp residue-uniform bound

This is a new refinement of opposed_conjugacy.md and the previous opposed_reflections.md theorem, not of the different consecutive-reflection pair. All graph statements below concern actual simple C4-free graphs, with no assumption of regularity.

## Results

For fixed j>=0 and eta in {0,1}, N=(d+j)^2+floor((d+j)/2)+eta, let q_d be the maximum normalized unmatched count of nonprincipal roots under x -> -1-x and x -> 1-x. Let i_d be the integral spectral fraction, alpha_d the mean degree surplus above d, and r_d=dist(sqrt(d),Z). Set sigma=2j+3/2. Along a convergent subsequence we prove

    (4-8r) q >= 4(1-r)^2 i - sigma + 2alpha,              (1)
    (4+24r) q >= 4(1+r)^2 i - sigma + 2alpha.             (2)

At r=1/2 equation (1) is read without dividing by its zero coefficient. These inequalities can be combined with the general opposed path inequality and the new half-lattice debit. For example at j=0 and r=0, (2) reads 4q>=4i-3/2+2alpha, forcing q>=5/8 when i=1 and alpha=0; at r=1/2, (2) gives q>=15/32; at r=1/4 it gives q>=19/40.

In particular at j=0 for any asymptotically integral sequence (i_d->1),

    liminf q_d >= (10+sqrt(46))/36 = 0.466175... .         (3)

The earlier 9/20=0.45 bound applies to arbitrary spectra; (3) gives a uniform stronger restriction even for integral degree residues at the endpoints. No upper bound on q has been proved, so this does not rule out all integral spectra, much less all witnesses.

## Proof

Use the retained integral roots with |x|>2 after the same o(N) deletion as in opposed_reflections.md. Since both reflections map integers to integers, their maximum matching counts split into integral and nonintegral subsets. In particular the unmatched counts of the retained integral subset are at most those of the full multiset plus the number of deletions. This is important: arbitrary selected subsets need not have that property.

Let h=sqrt(d), r=dist(h,Z). On each alternating path with k vertices the magnitudes are consecutive distinct positive integers. The minimal possible scaled deviation energy, among all sets of k distinct integers (even allowing negative integer magnitudes), is

    C_k(r) = k(k^2-1)/3 + 4k delta_k^2,
    delta_k = r for odd k, 1/2-r for even k.

Indeed a consecutive integer block has integer center for odd k and half-integer center for even k, and the nearest such center minimizes the quadratic deviation. An optimal block is also a block of the k closest integers to h (ties harmless). The unrestricted minimization is a lower bound on actual positive magnitudes. In particular
    C_1=4r^2,
    C_2=2+8(1/2-r)^2,
    C_3=8+12r^2.

The increments C_{k+1}-C_k are nondecreasing, since they are four times the squared distance of the (k+1)-st closest integer. Thus for every positive integer m the affine support through C_m,C_{m+1}, with A_m=C_{m+1}-C_m and B_m=m A_m-C_m>=0, gives C_k>=A_m k-B_m. The first two supports have

    A_1=4(1-r)^2, B_1=4-8r;
    A_2=4(1+r)^2, B_2=4+24r.

For an elementary polynomial check of these two supports, the first is equal at k=1,2. For k>=3 its right-hand affine function is at most 4k-4 (its value at r=0). The difference between the base variance k(k^2-1)/3 and 4k-4 equals (k-3)(k-1)(k+4)/3>=0. The second support is equal at k=2,3 and lies below C_1 by 16r. For k>=4 the affine function is at most 9k-16 (its value at r=1/2). The difference between the base variance and 9k-16 equals (k-4)(k^2+4k-12)/3>=0. The seven-lemma Lean module checks both polynomial support arguments, finite summation and the uniform optimization.

The number of alternating components equals (S_++S_-)/2, so summation over the retained integral spectrum gives E_int >= A_m n_int - B_m (S_+^int+S_-^int)/2. The raw energy budget on all nonprincipal roots bounds E_int<=N(sigma-2alpha_d)+o(N), by the uniform retained scale comparison. Hence
    B_m q >= A_m i - sigma + 2alpha
for every fixed positive m. Equations (1),(2) are m=1,2.

For j=0 and i=1, discard the nonnegative 2alpha in (2). Put r_*=(sqrt(46)-2)/12 and q_*=(10+sqrt(46))/36. The exact identity

    4(1+r)^2-3/2-(4+24r)q_* = 4(r-r_*)^2

proves (3) since 4+24r>0. The minimum is attained in this scalar relaxation at r_* in (0,1/2). There are infinite integer-degree sequences with r_d->r_* (take d=k^2+floor(2r_* k)). This is not an existence or nonexistence conclusion about their actual graphs.

## Sharpness in the integral multiset relaxation

At r=r_* let a=3q_*-1 and b=1-2q_*; a,b>0. Mix length-two paths of limiting count a per root and length-three paths of count b per root, with the two signs of orientation equally frequent. At h with fractional part r_*, the length-two magnitudes can be the floor of h and its successor; length-three magnitudes can be the predecessor, floor and successor. The minimal energies C_2,C_3 both lie on the second support line. Thus 2a+3b=1, a+b=q_*, and their total scaled mean energy is A_2-B_2 q_*=3/2. Within each sign-orientation chain, the length-three paths use the length-two signed magnitudes and one extra endpoint. Counting multiplicities gives exactly the claimed maximum matchings; the two sign orientations do not mix because signs alternate with integer magnitude parity. Rational proportions approximating a,b suffice. The signed trace cancels between opposite orientations. These are complete integral multisets, not actual graph spectra. They show the uniform constant cannot be improved from only this integer path relaxation and the leading raw-energy budget.

No new root proof or publication follows. Actual graph transfer remains mathematical; the exact finite scalar and sum results are the companion Lean module.
