# An explicit conductor for minimal covers with k odd primes

Let P be an inclusion-minimal cover of one prescribed target parity by k distinct odd primes. Each p in P has a fixed shift residue r_p. Every admissible pair of Fibonacci indices (s,t) must satisfy F_s+F_t²=r_p modulo at least one p. The degrees of freedom used below are ordinary-index lifts preserving the fixed parity and admissibility; in particular steps divisible by 6 suffice. Write T_p for the order of the Fibonacci companion matrix modulo p, equivalently the first full pair period.

The simultaneous-period and private-fiber arguments are developed in W47 at commit 3c9ce997a5f06d1b10da72e36965b0ea60263bc6, in weighted-cover/third-largest/JointPeriodBound.lean, JointPeriodCapacity.lean, JointPeriodIncidence.lean, and JointPeriodNormalized.lean. The joint-census/residue-covers/six-period-results.md and TernaryCover.lean in commit 2fc053f3f96c2fa0c1bd83cedb316d1ad5ea6d46 give the preceding prime-power projection and regular-subcover analysis. The calculation here applies the one-variable quadratic bound on each power layer and sums over every layer.

Fix a prime q, including 2 or 3. Put D=lcm(6,{T_p:p in P}), b=v_q(6), e=v_q(D), and w_p=v_q(T_p). For every j from b to e−1 set d=D/q^(e−j). The low subfamily with w_p≤j is proper, hence it misses some admissible pair (s₀,t₀). Its periods divide d, and 6 divides d. It consequently misses all the lifts (s₀+id,t₀) for integers 0≤i<q^(e−j). For a remaining prime with w_p>j the order of the d-th power of the companion matrix is exactly q^(w_p−j): taking this power removes all other prime factors of its order, and exactly j copies of q.

For p≠5 the roots α,β of the Fibonacci characteristic polynomial are distinct over the splitting field, including for p=3. They satisfy β=−α⁻¹. Since d is even, β^d=α^(−d). Diagonalizing the companion matrix thus shows that α^d has order q^(w_p−j). As i varies there are exactly q^(w_p−j) values x=α^(s₀+id), uniformly repeated. With the fixed parity of s, prescribing F_s prescribes (x−(−1)^s/x)/(α−β). This is a quadratic equation after multiplying by x. It has at most two roots, so the fraction of the lifts hit by p is at most 2/q^(w_p−j).

For the exceptional prime p=5 the pair period is 20 and F_n=n·3^(n−1) modulo 5 for n≥1; this follows from the repeated characteristic root 3, or by direct substitution in the recurrence. The formula also gives the period 20 since 3 has order four and the coefficient n has period five, and the companion matrix has a nonzero nilpotent part. If q=2 then an active p=5 requires w_p=2 and j=1, so the trivial fraction 1 equals the required upper bound. If q=5 then an active p=5 requires j=0. Here 4 divides d and 5 does not divide d. Hence 3^(s₀+id−1) is constant nonzero while s₀+id runs uniformly modulo 5; just one of the five residue values gives the prescribed target. For all other q, p=5 is frozen. These arguments justify the seed 6 without inflating it to 120.

The entire lifted line is covered, giving the exact necessary inequalities

   1 ≤ Σ_{p:w_p>j} 2 q^(j−w_p)                  (b ≤ j < e).

Allowing the private pair to depend on j is valid because the right side is independent of it. Sum first over j, then over primes, to obtain

   e−b ≤ [2/(q−1)] Σ_{p:w_p>b} (1−q^(−(w_p−b))) < 2k/(q−1).

The final strict inequality holds for every k>0; if there are no active primes its left side is zero. In particular e−b ≤ ceil(2k/(q−1))−1. If q>2k then e=b. Consequently every T_p divides the explicit integer

   C_k = 6 · ∏_{q prime, q≤2k} q^(ceil(2k/(q−1))−1).

Every cover prime is then an odd prime divisor of gcd(F_(C_k),F_(C_k+1)−1). Both Fibonacci conditions follow from the full pair period. Thus for an a priori bound k, all minimal covers of size at most k admit a finite explicit prime universe and a finite index test. It suffices to test pairs of index residues modulo C_k and CRT-compatible assignments, preserving the original admissibility conditions. The size of this conductor generally makes the direct finite search impractical. This theorem concerns full parity covers. A fixed target integer can avoid primes even without a finite periodic cover.
