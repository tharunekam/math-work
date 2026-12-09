# Complete quadratic complementary-weight and unit chart

Ordinary arithmetic theorem continuing W23/W104's inverse-subfield and carry-comb work; not the registered universal theorem. In particular the chart is a necessary restriction, not a classification of four-uniform powers.

Let n=2b, Q=2^b, M=Q^2-1, and suppose the subfield of degree b and at least one divisor a of n not dividing b are forced inverse rotations. Additional divisors may be included. The rotation indices agree on common subfields: 2 has multiplicative order g modulo 2^g-1 for g>=2, and the g=1 condition is vacuous. Generalized CRT therefore yields a single rotation modulo n (the lcm of b and a is n). Rotate d so that d=-1 modulo each subfield order. Write L=lcm(2^c-1 for all selected degrees c), T=L/(Q-1), S=(Q+1)/T. These are odd integers, T>1, TS=Q+1. The exact normalized arithmetic chart is

    d=L*s-1, 1<=s<=S.

Every compatible rotation orbit occurs exactly once: the normalizing index is unique modulo n by CRT. The s=S member is inversion, with complementary weight 1. For 1<=s<S put z=T*s. Then 0<z<Q and

    d=Q*(z-1)+(Q-1-z).

The two summands are disjoint b-bit blocks. Write wt for binary Hamming weight and v2 for the 2-adic valuation on positive integers. The lower block is the b-bit complement of z. The upper block is z-1, whose weight is wt(z)-1+v2(z) because subtracting 1 clears the least significant 1 and sets the trailing zero bits. Thus

    wt(d)=b-1+v2(s),
    wt(M-d)=b+1-v2(s).

Here T is odd. This establishes the entire weight profile, not just the earlier low-complement band. The least noninverse complementary weight (if S>1) is b+1-floor(log2(S-1)); equivalently b+1-floor(log2 S) since S>1 is odd. Each positive valuation v corresponds to exactly floor((S-1)/2^v)-floor((S-1)/2^(v+1)) noninverse members, and the same formula applies at v=0. All counts are exact before the unit test.

**Exact unit refinement.** Modulo Q-1, d=-1. Modulo Q+1, d=-2Ts-1. Since gcd(2Ts+1,T)=1, the permutation condition is exactly gcd(2Ts+1,S)=1. Let P be the primes dividing S but not T, and let g range over squarefree products of P with Möbius signs mu(g). For v>=0 let U=floor((S-1)/2^v). Among s=2^v t with 1<=t<=U, the forbidden divisibility g|2Ts+1 is equivalent to t=r_g mod g, where r_g=-(2^(v+1)T)^(-1) mod g, chosen in [0,g-1], and r_1=0. Inclusion-exclusion gives

    F(v)=sum_g mu(g)*(floor((U-r_g)/g)-floor(-r_g/g)).

Thus the exact number of unit exponents with complement weight b+1-v is F(v)-F(v+1), plus the separate inverse member at weight 1. Summing gives S*product_{p in P}(1-1/p): on the full interval 1<=s<=S, each p excludes one residue class. No field enumeration or differential-uniformity assumption is involved in these counts.

For the special pair (2h,3h), n=6h, set q=2^h. Then T=q+1 and S=q^2-q+1. The ordinary noninverse counts are 2^(w-h-2) at weights h+2<=w<=2h+1 and (q-1)*2^(w-2h-2) at weights 2h+2<=w<=3h+1. This follows by evaluating the floors above using S-1=q(q-1). This proves the previous carry-comb count on its entire remaining range for this pair and handles every odd multiple (2h,Bh), B odd, via the same general formula.

## Applications and independently replayed counts

Existing W23/W104 complete ordinary classifications force inverse at degrees 32 and 48 for n=96; at 40 and 60 for n=120 (60 via overlap 20), and also at 24 for n=120. These are inputs from prior work; no new priority or universal result is claimed.

- n=96: T=65537, S=4294901761, sieved primes 193 and 22253377. There are 4272648192 normalized units. The unique weight-18 member is the previously excluded dyadic. The next weights 19,20,21,22,23,24 contain respectively 2,4,8,16,32,63 units.
- n=120, degrees 40/60: T=1048577, S=1099510579201, primes 241 and 4562284561; 1094948294400 units.
- n=120 with degree24 added: T=252707057, S=4562284561 (prime), 4562284560 units. No noninverse complement below weight29; weights29,30,31,32,33,34,35 contain exactly 1,1,2,4,8,17,34 unit candidates. These counts do NOT exclude those remaining units or prove a(120)=1.

The independent arithmetic script enumerates 2,767,340 actual normalized exponents across small (2h,Bh) pairs, comparing direct binary weights and gcds with the formula, and computes the full large histograms using Möbius inversion. Separate cyclic-carry dynamic programming provides a second check on the ordinary count for pairs (2,3) and (2,5). The arithmetic theorem holds with any compatible set of divisors; applications beyond the established inverse-only inputs remain conditional.

Kernel status: the small generic binary-block helper is staged separately and uncompiled at creation. The full arithmetic and unit-profile theorem is an ordinary proof, not an official slot or a kernel verdict. Do not file it as H4 or any existing residue-parent child.
