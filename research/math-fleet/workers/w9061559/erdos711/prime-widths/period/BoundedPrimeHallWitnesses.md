# Bounded prime Hall witnesses at every fixed linear width

Let W_n be the least positive slot count admitting distinct representatives for the primes at most n, with the offset uniform modulo their product. For every fixed b>0, for all sufficiently large n there is a set of at most E_b primes whose rows alone obstruct a matching in floor(bn) slots. Moreover

    P(W_n>floor(bn)) ≥ c_b n^(1−E_b).

One may take k=max(1,floor(b)), t=k+1, E_b=t^k. For any k≥1 with b<k+1, more generally a box with t_j≥2 levels in coordinate j and sum_j 1/t_j<1 gives E_b=product_j t_j. At 2<b<3, t_0=2,t_1=3 gives the six-row pattern; the separate overlap calculation gives the sharper probability ≫_b 1/(n log⁶ n), not merely the general bound above.

## Prime boxes from elementary density

Fix k and b<k+1 and write Δ=k+1−b>0. Take small positive η depending only on k and Δ. Set M=floor(η n), C=floor((1−2kη)n). Construct the k-partite hypergraph on k copies of [0,M] in which a tuple (g_0,...,g_(k−1)) is an edge if p=C+sum_j g_j is prime. Every p is at most n. The edge density d is ≫_η 1/log n: for any fixed values of the first k−1 coordinates, the allowed values of the last give an interval of length M+1 with endpoints in a fixed proportional neighborhood of n. The prime number theorem with its uniform relative error for endpoints in that neighborhood supplies ≫_η n/log n primes.

A k-partite graph of density d has at least d^(t^k) (M+1)^(kt) homomorphisms of the complete k-partite t×...×t box, with ordered vertices and repetitions permitted. Here is one verification without a hypergraph counting assumption. If f is the edge indicator and each vertex variable is drawn independently uniformly, the assertion is that the expectation of the product of f over the box is at least (E f)^(t^k). Induct on k. Condition on the t choices from the first coordinate. The box product becomes the (k−1)-coordinate box product of the function obtained by multiplying f over those t choices. Apply induction to this function (the same argument applies to all nonnegative bounded functions). Jensen in the conditioned choices bounds the resulting expectation below by the (t^(k−1))-th power of the expectation of the single remaining-coordinate average. That expectation is E_y[(E_x f(x,y))^t]≥(E f)^t by Jensen again. For k=1 the product has expectation (E f)^t. The identical induction with coordinate sizes t_j gives density exponent product_j t_j.

Of these box homomorphisms, O_(k,t)(n^(kt−1)) have an equality of two selected values within one part or an equality of sums belonging to different index tuples. Each such equality is a nonzero linear equation in the kt labeled variables, fixing one variable given the others. The number of equations is fixed. As (log n)^(t^k)=o(n), a box remains with E_b=t^k distinct prime sums; the analogous count with sum_j t_j variables holds for unequal sizes.

## Compressing the full rows

Fix such a box, writing its shifts g_(j,i) with i=1,...,t in part j=0,...,k−1. For each index tuple i prescribe the prime and first hit

    p_i = C + sum_j g_(j,i_j),
    r_i = A − sum_j j g_(j,i_j).

Choose any integer A in [(1−4kη)n,(1−3kη)n]. All r_i are between (1−(4k+k(k−1)/2)η)n and (1−3kη)n. Consequently 1≤r_i≤p_i and, after making η small enough, r_i+k p_i>bn for all tuples and all large n. For example it suffices to require η times 4k+k(k−1)/2+2k² be smaller than min(Δ/2,1/4). Thus every positive hit through floor(bn) is among levels 0≤ℓ<k. At any such level

    r_i + ℓ p_i = A+ℓ C + sum_j (ℓ−j)g_(j,i_j).

The index i_ℓ is absent. Therefore the total number of available slots for the t^k prime rows is at most k t^(k−1)<t^k. With unequal sizes the corresponding bound is E_b sum_j 1/t_j<E_b. This is a Hall obstruction regardless of all remaining rows.

Because the primes are distinct, the chance of any one prescription is product_i 1/p_i≥n^(−E_b). The Ω_b(n) choices of the common shift A give disjoint prescriptions, since the first residue of any one fixed label distinguishes them. Summing proves the probability bound and the bounded certificate assertion.

## Relation to earlier lower bounds

Ruzsa's 1995 paper “Few multiples of many primes” controls the size of the neighborhood of a growing family of primes by constructing a random set of slots. Chen's more recent lower bound uses the square-residue digit construction of Green and Ruzsa to obtain superlinear worst-case widths. Their extremal width conclusions are stronger than the fixed-multiple existence consequence here. The displayed argument gives a certificate cardinality depending only on the multiplier, applies for every sufficiently large ambient n, and bounds the fraction of all CRT offsets that realize such a certificate. The complete-box count and coordinate-deletion construction are elementary ingredients. No priority claim is asserted.

Ruzsa, Studia Scientiarum Mathematicarum Hungarica 30 (1995), 123–125: https://real-j.mtak.hu/5473/1/StudScientMath_30.pdf

Chen, “Improved Bounds for Distinct Multiples in Intervals”, lower-bound construction: https://arxiv.org/abs/2607.26450
