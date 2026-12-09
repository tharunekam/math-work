# Recovering the two prime-word heights

At the ordinary prime coordinate j retain only the original discrete logarithm digit minus its modulus when the coordinate is active. Its radix is 2q. A marker at j=2^t−1 also records the t-th bit of the height h and bits 2t and 2t+1 of h². Each of these three columns contains 0 or 1 in one word. In a pair sum it ranges over 0,1,2. The weights 1,3,9 therefore permit all three column sums to be recovered in radix 27. The largest individual tag is 13 and the largest pair is 26.

Summing the columns with their binary place weights gives a+b and a²+b². These two integers determine the unordered pair. Adding back one q for each of those heights exceeding j recovers the original prime-digit sums at every coordinate. Every compressed collision is thus an original collision and the original surviving labels give one Sidon set.

The capacity at height k≥1 equals 2^k (∏q_j) 27^(1+⌊log₂ k⌋). For c=√2−1<5/12 the exact inequality 27⁵=14,348,907<4¹²=16,777,216 implies 27^c<4. With B=⌊log₂ N⌋ and R=⌊√B⌋, the resulting candidate bound on the fixed infinite set is

N^c ≤ B A(N) [2(R+1)]^10 2^(3cR+4c+3), for N≥2^(100000²+300000).

The mixed-radix-64 predecessor used exponent 11 on the polynomial term. The original width-2k word had exponential coefficient 4cR. The root Erdős 39 asks for counting exponents approaching 1/2. The new bound stays at c.

The finite replay checks every pair of 512 heights, all 49,770 word pairs in a five-coordinate example, all 27 possible local tag sums, the small integer power inequality and exact marker widths up to height one million. PayloadCapacityBound gives an independent range bound for every encoding that recovers coordinate sums on the full digit box: twice the output range minus one must contain at least ∏(2q_j−1) sums. For moduli q_j≥2·4^j this requires capacity at least (1/3)∏2q_j.
