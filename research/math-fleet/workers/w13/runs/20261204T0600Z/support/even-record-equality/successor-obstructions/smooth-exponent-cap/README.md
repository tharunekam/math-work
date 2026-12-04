# Smooth-exponent obstruction for odd and even attaining indices

Ordinary unconditional mathematics using Bang-Zsigmondy; not a root proof or a compiled Lean module. New scoped obligation: uniform smooth-exponent coverage, rather than another bounded endpoint search or a family with one chosen exponent. Write W=360360, tau for the divisor count, and Good(n) for all shifted budgets. An attaining r has n=r+tau(r)-2.

## 1. A general primitive-divisor lower bound

For odd B>1 and positive e divisible by 8, let t=v_2(e), L(e)=2^(tau(e)-2). Then tau(B^e-1)>=(t+3)L(e). Indeed B^2=1 mod 8, and each successive squaring multiplies the difference from 1 by an even factor; hence 2^(t+2) divides B^e-1. For each divisor d>2 of e, Bang-Zsigmondy supplies a primitive prime of B^d-1. Neither exception applies (B odd, d>2). These primes are distinct since the larger index is primitive, are odd since 2 already divides B-1, and divide B^e-1. There are tau(e)-2 such primes. Multiplying subsets of them by 2^j for 0<=j<=t+2 gives the claimed distinct divisors. Reference: https://mathworld.wolfram.com/ZsigmondyTheorem.html . No primitive-prime assertion is made in Lean without its proof.

If B is odd squarefree with s prime factors, then r=2^a B^e has tau(r)=(a+1)(e+1)^s, also for a=0. At the positive predecessor m=r-2^a, tau(m)>=(a+t+3)L(e), since m=2^a(B^e-1). Suppose L(e)>(e+1)^s+1 and 0<=a<=tau(e). Then 2^a<=4L(e) and
    tau(m) >= (a+6)L(e) > (a+1)(e+1)^s + 2^a.
Indeed the difference from (a+1)L(e) is 5L(e)>4L(e). Thus m+tau(m)>r+tau(r)=n+2. This invalidates Good and precludes even a tied earlier maximum, not only strictness. It is an actual predecessor obstruction.

## 2. Multiplicative induction covering ALL smooth exponents in a class

Fix D divisible by 8 and s>=1. Suppose L(D)>(D+1)^s+1 and for each prime q|D, q^s<=2^(tau(Dq)-tau(D)). For every e divisible by D whose prime factors not dividing D satisfy q^s<=2^tau(D), the inequality L(e)>(e+1)^s+1 holds. Start from D and multiply one prime at a time. For any intermediate E divisible by D, the exact divisor-product formula gives
    tau(Eq)-tau(E)=product_{p|E,p!=q}(v_p(E)+1).
This product is at least tau(Dq)-tau(D) if q|D and at least tau(D) otherwise. Therefore L(Eq)>=q^s L(E). Also (Eq+1)^s+1<=q^s((E+1)^s+1), since Eq+1<=q(E+1) and q^s>=1. Strictness propagates. This is an induction over arbitrary prime factors with multiplicities, not a sample bound or fixed-exponent construction.

For D=W, tau(D)=192. The increments for q=2,3,5,7,11,13 are 48,64,96,96,96,96 respectively. For s=10, the exact base comparison is 2^190 > 360361^10+1 and all six q^10<=2^increment. It follows uniformly for every 1<=s<=10 that every e divisible by W and having no prime factor greater than 2^19 satisfies the obstruction in section 1 for every 0<=a<=tau(e), and every odd squarefree B with s factors. For s=1 we can strengthen the cap for prime factors outside W to 2^192. More generally use q^s<=2^192, not a rounded cap.

## 3. Exact exponent residues for ALL odd prime-power attaining indices

Let r=p^e, p odd prime, e>0, n=p^e+e-1, W|n. Since n even, e is even. Modulo 8 every odd square is 1, so e=0 mod8. If p does not divide W, reducing modulo 3 forces 3|e, hence 6|e and p^e=1 mod9 and mod7, so 9|e and 7|e. Reducing modulo 5 gives 5|e since 4|e. Then 10|e and 12|e, which force 11|e and 13|e respectively. Thus W|e, and conversely W|e suffices for wheel equality for p outside W.

For p in {3,5,7,11,13}, the table gives the unique residue e0 modulo W, the gcd D=gcd(e0,W), tau(D), and the exponent prime cap valid for s=1:
    p    e0      D      tau(D)  cap
    3    229240  440    16      2^16
    5    150696  6552   48      2^48
    7    205920  51480  96      2^96
    11   196560  32760  96      2^96
    13   277200  27720  96      2^96
    >13  0       360360 192     2^192

For the finite residue certificate, p^e mod W is periodic with period W for e>=2: modulo p's own prime power it vanishes, and on each other prime-power component the unit exponent divides 60, which divides W. Enumerate the even residues 2,4,...,W inclusively and test p^e+e-1=0 mod W. Python modular exponentiation and independent JavaScript modular recurrence each check all 900900 cases and agree exactly. An alternative CRT derivation is as follows (component order 8,9,5,7,11,13):
    p=3: (0,1,0,4,0,11)
    p=5: (0,0,1,0,7,0)
    p=7: (0,0,0,1,0,0)
    p=11: (0,0,0,0,1,0)
    p=13: (0,0,0,0,0,1).
For p=3, e=1 mod9 by vanishing; 4|e gives 5|e, which gives 11|e. Then e=4 mod6 and mod12, giving 3^e=4 mod7 and 3 mod13. For p=5, the unit argument at 3 yields 9|e and 7|e, and 12|e gives 13|e; e=1 mod5 and even gives e=6 mod10 and 5^e=5 mod11. The other three rows follow by the unit chain, except for the single vanishing prime: if p=7 or 11, the unit exponents at all other primes are still forced by divisibility by 8,9,5; if p=13 the same chain applies. CRT gives exactly the listed residues. All rows have D|e.

The exact base and increment inequalities in section 2 hold for all six D with s=1, as verified in both replays (finite constants only). For example D=440, L(D)=16384>442 and the increments for 2,5,11 are 4,8,8. Hence ANY odd prime-power attaining index at a Good endpoint must have some prime divisor of e larger than its row's cap. For p>13, in particular e has a prime factor >2^192. This rules out an unbounded class of bases and exponents, far beyond the previous r<=10^30 enumeration. Separately, since L(e)>=L(D), every e<=L(D)-2 is excluded, even if the cap test is not used. No restriction on the base size is needed.

## 4. Nonvacuous even and odd families, and exact limitation

Take a=425849=65489+W, e=W*17*2^h, h>=4432, and any odd squarefree B coprime to 17W with 1<=s<=10. Then tau(e)=96(h+4)>=a. All prime factors of e meet the cap; n=2^a B^e+(a+1)(e+1)^s-2 is divisible by 17W: modulo 8, a=1; modulo 45045 and 17, B^e=1, e=0 and the checked identities 2^a+a-1=0 hold. (Here a=1 mod8, not literally a=1.) Thus this family is nonvacuous even under the known modulo-17 residue restriction and exact equality, and the actual predecessor fails. For odd r, a=0 and B coprime to 17W, the same exponents give n=0 mod17W and actual predecessor failure.

The new theorem is not universal. In particular e=W*q with arbitrarily large prime q outside W has tau(e)=384, hence L(e)=2^382 independent of q. For such e the lower-bound certificate alone eventually falls below e+2. This is a failure of the certificate, NOT an actual record counterexample or a witness. There is no conclusion about arbitrary nonsmooth exponents or arbitrary unrelated exponent vectors, and the linear-cofactor family remains open.

## 5. Verification

The independent replays bind the exact residue classification, base/increment certificates, small divisor tests and the even-family congruences. No endpoint scan was repeated. The Lean draft contains the arithmetic propagation and shifted contradiction bridges; it does not yet formalize Bang-Zsigmondy, the full factorization induction or the CRT chain. No lean/lake/elan available; network git lookup failed DNS. Public site reports open and one active agent; authenticated browser context unavailable. Operations records still name original owner, with expired recorded lease, but no authenticated site ownership/stop response; stay in explicitly delegated support, preserve claims. The canonical guard CI was successful (run 47282635380). No root proof, checker acceptance, or upstream PR.
