# Long chains forced by divisibility of the exponent

Let q≥11 be prime, j≥2, s=q^(j−1), and X=4ˢ. Use the uncharged repeated part of [the twin-terminal theorem](TWIN-MERSENNE.md). If D≥3 and every integer from 1 through D+4 divides s+1, then **each of the following numbers is an ordinary prime in the same part**:

    p_d = 1 + 2^(d−2)(4X−1),      3 ≤ d ≤ D.

The numbers form a Cunningham chain of the second kind: p_(d+1)=2p_d−1. Each later prime supplies the one before it. In particular this is a family of implications for arbitrary D. For example, D=12 follows from 720,720 dividing s+1. The hypothesis is a further restriction on the exponent. The unconditional seven-prime result is in [FIFTH-SUPPLIER.md](FIFTH-SUPPLIER.md).

## Finite divisors of alternative vertices

The least terminal r=2X−1 has selected parent h=4X−3 and the next terminal is p₃=8X−1. All prime factors in the part exceed X. A selected edge with multiplier c<X must use c=2ᵏ, k positive and odd. Indeed any odd divisor prime would be an ordinary child smaller than X or introduce a factor of 53.

Write a vertex of binary degree d as 2ᵈX−b with 1≤b<2ᵈ. A small multiplier 2ᵏ gives the next degree d+k and offset 2ᵏb+1<2^(d+k). We only need this representation until degree D+4.

* Any other terminal of degree d≤D+4 would have odd degree d≥5 and prime exponent 2s+d=2(s+1)+(d−2). The odd number d−2≥3 divides this exponent properly. Thus no such terminal exists.
* A small predecessor of h would be g=2ᵏh−1. If 2+k≤D+4, then k+1 divides s+1, so 4^(s+1)≡1 modulo 2^(k+1)+1. It follows that h≡−2 and hence 2^(k+1)+1 divides g. This is a proper divisor larger than one.
* A predecessor g=2ᵏp_d−1 with k≥3 and d+k≤D+4 has a proper divisor 2ᵏ−1. In fact k divides s+1, so 4X=4^(s+1)≡1 modulo 2ᵏ−1. Therefore p_d≡1 and g≡0. Only k=1 can extend this path within the specified degrees.

These divisibility statements follow directly from geometric factorization. They require neither primality tests of the proposed divisors nor a list of known Mersenne primes.

## Lower and upper bounds for the actual product gap

Suppose some p_d with d≤D is absent from the selected path. Take i<D at its last consecutive vertex starting from p₃; D=3 is already settled. The vertices of the two specified paths through degrees 1,…,i each contribute at most 2^(−d)/(X−1) to the sum of 1/(p+1). Their total, in units of 1/(X−1), is at most 1−2^(−i).

For either path the first further predecessor, if present, has value g with g−1≥2^(D+5)(X−1). For a multiplier below X, the preceding exclusions force the new degree to be at least D+5, and c(2ᵈ−b)≥2. For a multiplier at least X the same inequality follows from X≥2^(D+5) and the current vertex being at least X+1. This last size bound follows from s+1≥D+4. The geometric path bound therefore contributes at most 2·2^(−D−5) on each of the two paths.

All other terminals have odd binary degrees at least D+5, separated by at least two. Their path contributions in the same units total at most (8/3)·2^(−D−5). Adding the three tails costs less than 2^(−D). Since i≤D−1, the entire reciprocal sum is strictly below [1−2^(−D)]/(X−1).

But the true product gap is (1−X^(1−q))/(X+1), bounded above by that reciprocal sum. Multiplying by X−1 gives a quantity at least (X−1)²/[X(X+1)]>1−3/X. Since X≥2^(D+5), this exceeds 1−2^(−D), a contradiction.

Finally none of p₃,…,p_D is a binary root. Such a root p would exceed X+1 and divide X^q+1, so X would have order 2q modulo p, requiring q to divide p−1. Instead, s=q^(j−1)≡1 modulo q−1 gives X≡4 modulo q, and p_d−1≡15·2^(d−2) modulo q. Thus p_D has a further ordinary supplier, and the largest odd prime of the perfect integer is at least 2p_D−1.
