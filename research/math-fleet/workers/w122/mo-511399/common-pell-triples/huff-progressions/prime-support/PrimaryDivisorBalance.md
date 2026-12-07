# A polynomial bound for every primary part of the reciprocal gcd

Normalize a collection of integral reciprocal rows by dividing all entries k,l,n,w by their common positive gcd. Let G=gcd(K,V) of the two resulting products. Suppose the collection has at least two distinct proper matched orbits. For every prime q dividing G and H=G/q^v where v=v_q(G),

    q^v ≤ (4 H²)^6 = (2H)^12,
    G ≤ 4096 H^13,
    q^v ≤ (2G)^(12/13).

The same bounds apply to the presentation forced by any putative six-input chart. Normalization divides K,V and all branch coordinates by the same square and preserves the original positive inputs. It is essential here because arbitrary common multiples of all row entries are allowed before normalization.

## Clearing coefficients outside q

Take two different rows and their numerically oriented positive factor ratios R₁,S₁,R₂,S₂. A self-paired R=1 is also allowed as one member of a pair with a different row. Set uᵢ=√Rᵢ, vᵢ=√Sᵢ. The eight-term signed identity and the four-dimensional rank theorem for minimal vanishing blocks are proved in FinitePrimeSupport.md. Its real proof applies when u=1 as well: positive denominators and nonzero v−v⁻¹ are all it uses, along with distinctness up to inversion.

Let m=(v_q(R₁),v_q(S₁),v_q(R₂),v_q(S₂)) with signed integer entries. Each term has q-exponent t·m/2 where t is one of the eight signed index vectors in verify-positive-torus.py. The q-exponents differ by integers since the two valuations of the R coordinates are congruent mod 2 and the same holds for S. Indeed the sum and the difference of two factor valuations have identical parity.

Outside q all four ratios have numerator times denominator dividing H by the placement lemma in ../ReciprocalHuff.md. For each p|H, put A_p=max_i |v_p(Rᵢ)|, B_p=max_i |v_p(Sᵢ)|. Their values are at most v_p(H) and give the common respective parities. Multiply the eight terms by p^((A_p+B_p)/2) for every such p. The stripped coefficient of every term is now a positive integer divisor of H²: after clearing, its p-exponent is a nonnegative integer no larger than A_p+B_p≤2v_p(H). There are no other primes. Clear a common q-power as well to make all eight q-exponents nonnegative integers.

Inside a minimal vanishing block, sort terms by these exponents. Across a cut between consecutive distinct exponents e<f, the signed sum of the terms below the cut is a nonzero integer by minimality and is divisible by q^f. Its absolute value is at most 4H² q^e, since each sign occurs at most four times and all coefficients are positive divisors of H². Consequently q^(f−e)≤4H². Ties have difference zero.

## Four independent adjacent differences

Adjacent exponent vectors in each sorted block span all within-block differences by telescoping. The rank theorem supplies four independent adjacent differences, forming an integer 4×4 matrix A. For each row we have

    |(Am)ᵢ| ≤ 2 log_q(4H²).

The companion verifies exactly that every nonsingular choice from the possible monomial differences has inverse maximum row-sum norm at most 3. It computes determinants and every cofactor with integer arithmetic. Either orientation of each difference is allowed since changing the sign of a row of A changes the sign of a column of its inverse. Thus max_i |mᵢ|≤6 log_q(4H²).

This argument covers each proper row by pairing it with a different proper row, and covers the possible self-paired source by pairing it with a proper row. At least one normalized entry is a q-unit. If it is in a K pair, the absolute q-valuation difference for that pair equals v_q(K). If it is in a V pair, it equals v_q(V). Hence v≤max |mᵢ| over the covered rows. Exponentiating gives the claimed inequality.

## Finite arithmetic search

For fixed H, enumerate all q^b≤4096 H^12 with prime q∤H, then enumerate the coprime placements whose products divide G=H q^b and reconstruct each common slope and its original charts. This is an explicit exhaustive algorithm with no bounds on the original coefficients or positive inputs. For an arbitrary unnormalized presentation discard common factors first. Its off-q cofactor then divides H, and the same finite bound applies with that smaller cofactor. If q disappears in normalization, all placements already divide the remaining cofactor. The specialized exact comparisons in OneFreePrime.md are much faster for individual small H.
