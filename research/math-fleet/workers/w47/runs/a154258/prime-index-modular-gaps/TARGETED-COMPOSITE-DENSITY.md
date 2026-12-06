# A targeted Fibonacci-input subsequence with an exact composite-pair density exceeding 81 percent

Let F_j be the Fibonacci numbers. Set b=616 and let k range through positive integers satisfying

    12k ≡ 2424 (mod 52,455,147,544,800).

For n=F_(12k)+F_b², consider **all** index pairs s,t≥0 for which p=n−F_s−F_t² is positive and odd. Along this infinite arithmetic progression, at least the following fraction of those pairs have composite p, up to an error tending to zero:

    1,239,941,060,034,881,099,688,397,440
    / 1,528,634,724,414,854,148,892,800,000
    = 0.8111428062119406…

This counts candidate index pairs rather than distinct residual values. The complementary fraction is a set of sieve survivors and may contain composites. The calculation gives no counterexample to Sun's conjecture. It supplies an explicit difficult progression for exhaustive tests and an upper bound of 18.886% on the fraction of prime-bearing odd candidate pairs there.

## Periodic sieve certificate

Start at index period T=5,040. From the odd primes at most 10,000 select precisely those with (F_T,F_(T+1))=(0,1) modulo p. The resulting 30 primes are

    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 61, 71, 83,
    107, 167, 181, 211, 241, 281, 421, 503, 541, 631, 911,
    1009, 1427, 2161, 2521, 8641.

Primality is established by trial division, and this Fibonacci identity is checked by the doubling algorithm and again by direct recurrence. Both coordinates may therefore be enumerated modulo T. In the T×T table for k=202,b=616 there are 14,112,000 pairs with odd residual. Exactly 3,033,900 avoid all 30 primes. The other 11,078,100 have a prime divisor from the list.

Add the following ten primes. For each, P is its exact Fibonacci period, g=gcd(P,T), e=P/g. The ten e are pairwise coprime.

| Prime | P | g | e |
| ---: | ---: | ---: | ---: |
| 37 | 76 | 4 | 19 |
| 43 | 88 | 8 | 11 |
| 47 | 32 | 16 | 2 |
| 53 | 108 | 36 | 3 |
| 59 | 58 | 2 | 29 |
| 67 | 136 | 8 | 17 |
| 73 | 148 | 4 | 37 |
| 79 | 78 | 6 | 13 |
| 97 | 196 | 28 | 7 |
| 101 | 50 | 10 | 5 |

For each added q form an integer table W_q(a,c), 0≤a,c<g. Its entry counts pairs i,j modulo P with i≡a and j≡c modulo g and F_i+F_j²≠F_2424+F_616² modulo q. Every entry lies in [0,e²]. Compute them directly from the recurrence with period P. Let E be the product of the ten e, so T E=52,455,147,544,800.

Fix (s,t) modulo T that survives the base table. The reachable pairs modulo P have the specified classes s,t modulo g and each has a unique pair of lift indices modulo e. Consequently, by the Chinese remainder theorem on the two lift indices independently, exactly

    ∏_q W_q(s mod g_q,t mod g_q)

of its E² lifts survive all ten additional primes. Summing these integer products over the 3,033,900 base survivors gives the exact survivor count 288,693,664,379,973,049,204,402,560 out of 14,112,000 E²=1,528,634,724,414,854,148,892,800,000. Subtraction gives the displayed certified composite-pair numerator. The verifier checks the local residue periods and extension-factor coprimalities. As an independent consistency check, it explicitly expands the entire table to 10,080×10,080 for q=47 and to 15,120×15,120 for q=53. Those direct enumerations agree with the compressed formula at respectively 12,135,600/56,448,000 and 26,839,792/127,008,000 survivors.

## Transfer to all candidate pairs

The full table is periodic in both s and t, and the target has the same residues for every k in the displayed progression. Write v=12k=2h. For fixed b and sufficiently large k, the positive-residual domain contains the rectangular integer box [0,v−2]×[0,h−1], because F_(h−1)²<F_(v−1) and F_(v−2)+F_(v−1)=F_v. It is contained in [0,v]×[0,h+1]. Indeed F_(v+1)−F_v=F_(v−1)>F_b² eventually. Also the doubling identity gives F_(2h)≤2F_h F_(h+1), and (F_h+F_(h+1))²>2F_h F_(h+1)+F_b² eventually. The two boxes differ by only O(k) points. A periodic table has its full-period density in either growing box, with O_T(k) error; the parity-eligible denominator grows as a positive constant times k². For each of the 40 fixed test primes q, the exceptional equality n−F_s−F_t²=q permits only O(k) pairs, since for each t there are at most two s achieving a given Fibonacci value. Removing these exceptions proves actual compositeness at the asserted limiting lower density. Restricting t to t≥2 changes only O(k) pairs.

There is also a closed one-prime check. The sequence F_s modulo 3 has period eight with frequencies 1/4 for 0 and 3/8 each for 1 and 2. The value F_t² modulo 3 is zero with frequency 1/4 and one with frequency 3/4, and the parity test is independent because it uses indices modulo 3. Thus 3 divides the residual for precisely 11/32 of all odd candidates if 4|b and 9/32 otherwise. This includes cancellations where 3 divides the sum without dividing the two constituent differences individually.

## Exact upstream parity restriction

The upstream reduction at lefttosolve2/open-math-agents commit 59d40954bce334e5dab6607ac79ec70648461fb2 includes 1<s, 1<t, and Odd(F_s) or Odd(F_t), in addition to the odd-prime residual. The pair statistics above allowed every positive odd residual. On this specific target n is odd because 3∤616. The additional parity hypothesis retains precisely s,t both nonmultiples of 3. Rerunning the complete exact sieve with this extra condition gives

    990,979,979,333,027,615,816,906,880
    / 1,222,907,779,531,883,319,114,240,000
    = 0.8103472689595324…

of all **upstream parity-eligible** positive-residual pairs certified composite, up to o(1). The 5,040 table contains 11,289,600 such pairs with 2,425,524 survivors of the base primes. The complete 40-prime survivor numerator is 231,927,800,198,855,703,297,333,120. Direct expanding checks on q=47 and q=53 give 9,702,096/45,158,400 and 21,545,252/101,606,400 survivors respectively. Run `node targeted-composite-density.mjs --oeis` for this exact condition. Dropping s=0 or 1 and t=0 or 1 changes O(k) pairs in the transfer argument.

The eight-prime uniform bounds of 48.07908% for every specialized n and 46.64540% for every n hold unchanged under the full upstream parity requirement: the conditional classes depend only on (s,t) modulo 3, independent of the eight-prime period 560. The sufficient-and-necessary shared-factor criterion on its stated sector likewise applies to any further subset of parity-eligible pairs.
