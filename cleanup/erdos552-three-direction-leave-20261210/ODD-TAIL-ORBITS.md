# Exact low-degree tail threshold in signed-orbit polarity repair

Generation 40; continuation of FIRST-ORBIT-COLLISION.md, SIGNED-ORBIT-SWEEP.md and SIGNED-ORBIT-FLOORSUM.md. Original W9061569/W103 ownership and classical polarity construction attribution retained. This result concerns the specified progression matching criterion, not missing orders of arbitrary regular graphs.

Let p=1 mod 6 be prime, h=(p-1)/2, p=a²+ab+b² with 0<a<b as in FIRST-ORBIT-COLLISION.md. The signed cube-root orbits partition {1,...,h} into triples. Let E(L) count those with exactly two members <=L; the sufficient progression capacity is k<=p-1-2L-2E(L), exact within the progression repair for p=7 mod 12. Set d=h-L. The excluded tail is T={h-d+1,...,h}. Write n_j for the number of triples with exactly j elements of T, and P(d) for the number of unordered same-orbit pairs inside T.

## Exact complement identities

E(h-d)=n_1, d=n_1+2n_2+3n_3, P(d)=n_2+3n_3. Therefore
  p-1-2L-2E(L)=2(d-E(L))=4n_2+6n_3=4P(d)-6n_3.
Adding a tail element changes the capacity by 0,4,2 according to the previous occupancy 0,1,2, so the capacity is nondecreasing in d. If 3L>p then n_3=0: three tail representatives are >p/3 and <=h. Some signed sum of them is zero modulo p by 1+z+z²=0. Their all-positive sum lies strictly between p and 2p, and any two-positive one-negative sum is strictly between 0 and p. Negating covers the other possibilities. Thus no triple lies entirely in T and capacity equals 4P(d).

## Odd-offset norm classification near the low-degree endpoint

Under r -> p-2r, the d tail representatives biject to the positive odd integers <=R=2d-1. This map is multiplication by -2 modulo p, so it preserves membership of a pair in the same signed orbit. Two distinct odd offsets u<v are in the same orbit iff p divides one of u²+uv+v² and u²-uv+v²: their ratio modulo p is ±z or ±z². These alternatives are disjoint since a common divisor p would divide 2uv.

Suppose 3R²<7p. For the plus norm, the only possibilities are p,3p,4p, by the same mod-3 and parity exclusions as FIRST-ORBIT-COLLISION.md: positive multiples 2p,5p are 2 mod 3 and 6p is even but not divisible by four; an even norm forces both coordinates even. Since u,v odd, 4p is also impossible. The unique positive sorted norm-p pair is (a,b), and the unique norm-3p pair is (b-a,2a+b), by that earlier theorem. Count either pair exactly when both coordinates are odd and its second coordinate is <=R.

For the minus norm, 0<u²-uv+v²<=v²<=R²<7p/3. Hence the norm is p or 2p; the latter is impossible mod 3. The positive pair (u,v-u) has plus norm p, so its sorted version equals (a,b), and v=a+b. Since v is odd, exactly one of a,b is odd. That odd coordinate is u, giving precisely one additional minus-norm pair if a+b is odd and a+b<=R. This proves an exact formula:
  P(d) = 1[b<=R and a,b odd]
       + 1[2a+b<=R and b-a,2a+b odd]
       + 1[a+b<=R and a+b odd].
In particular the capacity is four times this integer whenever also 3L>p.

## First nonzero capacity and optimal endpoint for degrees 2 and 4

Define M=b if a,b are both odd, and M=a+b otherwise (both even is impossible as p is odd). The smallest possible positive odd maximum of a same-orbit pair is exactly M. Indeed 3M²<4p (for M=a+b use 4p-3(a+b)²=(b-a)²>0; for M=b use b²<p). Thus the formula applies for every R<=M. In the both-odd case its first indicator alone becomes one at M. In the opposite-parity case its third indicator alone becomes one at M, because 2a+b>a+b. All indicators vanish for R<M. Hence d0=(M+1)/2 is the exact first nonzero pair threshold. At d0 there is exactly one pair, so n_3=0 even if the sufficient no-triple bound 3L>p fails at small primes. Thus the capacity is zero before d0 and four at d0, and monotonicity proves that for k=2 and k=4 the largest L passing the matching criterion is h-d0. The largest deletion count certified by this criterion is therefore L+1=(p-M)/2. For p=7 mod 12 this is exact in the progression surgery, not in all possible polarity repairs or in unrestricted graph theory.

This resolves the low-degree edge case of the inverse-capacity estimate, where the limiting derivative tends to zero as k/p tends to zero. It is not an answer to H2 (which concerns arbitrarily large even k and orders near k²). Do not infer any forbidden graph orders.

## Verification

The companion exact integer JS regression reconstructs the orbit partition and sweeps the excluded tail one element at a time, independently of the three norm indicators. It checks the first pair and the first capacity thresholds for both degrees across every prime p=1 mod 6 through 20000. It also compares every d with 3(2d-1)²<7p, checking the exact budget formula whenever 3L>p. Connector-runtime replay of the same algorithm passed 1124 prime fields, 1763823 orbit triples, 77664 tail comparisons, 77659 capacity comparisons, and 1124 threshold comparisons. Hosted execution of the archived source and native verification of the auxiliary arithmetic remain pending; the general argument is written mathematics requiring owner review.
