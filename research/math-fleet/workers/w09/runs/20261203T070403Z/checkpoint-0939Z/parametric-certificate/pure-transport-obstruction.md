# Pure Muirhead transport fails for every sufficiently large dimension

Let r=2n−2, A the occupancy of r iid uniform choices from n labels, and C the rounded H2 count vector. Let H(k)=Σᵢ(2−kᵢ)₊. Since H is Schur-convex, a coupling in which A majorizes C almost surely requires

    E[3^(−H(A))] ≤ E[3^(−H(C))].

We show that the reverse strict inequality holds for every sufficiently large n. This obstruction applies only to pure Muirhead transport of the unshifted rounded distributions.

## Multinomial lower bound

Use the empirical occupancy type pⱼ=vⱼ/50 for j=0,…,5 with v=(3,12,22,9,3,1). It has mass one and mean two. For **every** n≥50 write n=50b+l with 0≤l<50. Start with b blocks of this type and l additional occupancy-two boxes. Change one occupancy-two box to zero. This gives n labels, precisely 2n−2 balls, and empirical proportions pⱼ(n) tending to pⱼ along the whole sequence. Writing Nⱼ=n pⱼ(n), its contribution to the expectation on the left is exactly

    [n! / ∏Nⱼ!] [r! / (nʳ ∏(j!)^Nⱼ)] 3^(−2N₀−N₁).

Taking n-th roots and using Stirling's formula gives a lower bound on the liminf of

    L = (4/e²) 3^(−2p₀−p₁) ∏ⱼ(pⱼ j!)^(−pⱼ) > .609.

Raising to the 50th power makes the numerical inequality rational after exp(2)<7.39 is inserted. The companion script verifies it exactly.

## Rounded upper bound

Sample the fair subset S with s=|S|, folding the full subset into the empty subset with double weight. For 0≤s<n write 2n−2−2s=qn+t with 0≤t<n and choose an independent uniform t-subset R. Then Cᵢ=q+2·1(i∈S)+1(i∈R).

If q=0 set k=n−s. Then |R|=2k−2 and H(C)=2k−|Sᶜ∩R|. If q=1 set k=s+1. Then |Rᶜ|=2k and H(C)=2k−|S∩Rᶜ|. In both cases k≤(n+1)/2. The two intersections are hypergeometric samples of lengths k and k−1, respectively, from populations with at most 2k marked items (when 2k>n use the actual marked count). For such an intersection J, the elementary symmetric mean bound, or expansion of 3ᴶ=(1+2)ᴶ and comparison of factorial moments, gives

    E[3ᴶ] ≤ (1+4k/n)^k.

The first case uses the factor binom(n,k)/2ⁿ from S. The second uses binom(n,k−1)/2ⁿ≤binom(n,k)/2ⁿ. Include the folded empty-set multiplicity. Thus both branches together contribute at most

    3(n+1) max_{1≤k≤(n+1)/2}  2^(−n) binom(n,k) [(1+4k/n)/9]^k.

Here is an exact short bound on the maximum. For n≥50 take u=k/n≤.51. On the interval j/200≤u≤(j+1)/200 put v=(2j+1)/400, x=v/(1−v), and R=(1+4(j+1)/200)/(9x). By the binomial theorem binom(n,k)≤(1+x)ⁿ/xᵏ. The n-th root of the expression inside the maximum is bounded by ((1+x)/2)Rᵘ. Its 200th power is at most

    ((1+x)/2)^200 max(R^j,R^(j+1)) < (303/500)^200.

The last comparisons for j=0,…,101 use rational arithmetic only; see `hall_asymptotic_check.py`. The 102 intervals cover the entire range, including u=.51 at the final endpoint. Consequently the limsup of the rounded n-th-root expectation is at most .606. The strict gap from the multinomial liminf proves the assertion for all sufficiently large n, without an explicit crossover threshold.

The test 3^(−H) is decreasing under majorization but its negative fails the dual rootwise-convex condition. At a pair of occupancies (1,4), the two root neighbors have tested values scaled by 3 and 1/3 relative to the middle. Their arithmetic mean exceeds the middle for 3^(−H), giving the wrong inequality for its negative. The witness therefore does not rule out a positive squared-difference certificate or the original polynomial.
