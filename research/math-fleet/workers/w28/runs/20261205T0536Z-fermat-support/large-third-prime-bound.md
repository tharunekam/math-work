# A restriction on every prime support beyond its least odd base

Let m be positive and N=4φ(m)=3m+1. Suppose N has at least two distinct odd prime factors. If r is its least odd prime factor and H is the nonempty set of its other odd prime factors, then for S=2^65+1,

    ∏_{s∈H}(1−1/s) < 1−1/S.

In particular, a three-prime support {2,r,s}, r<s, must have s<2^65+1. More generally if H has t elements then its smallest element is <tS. This effective bound applies to ordinary primes of every shape. It does not bound the exponents in N.

## Uniform reduction allowing any number of odd primes

Suppose the displayed conclusion fails, and put E=∏(1−1/s)^(-1)−1≤1/(S−1). Each s in H satisfies s≥S, since the whole product is at most each of its factors. We have 8|N by m>2 and evenness of φ(m), so 3m+1≥8rS and m≥S. Also gcd(m,N)=1, and any prime p|m is odd and different from 3 since φ(m)/m>3/4. We have p−1|φ(m). When p−1 involves a member of H, its reciprocal contribution 1/p is bounded by 1/(p−1). The sum of these upper bounds over all possible exponents is

    (Σ_{a≥1}2^(-a))(Σ_{j≥0}r^(-j))(∏_{s∈H}Σ_{e≥0}s^(-e)−1)
    = rE/(r−1) ≤ r/[(r−1)(S−1)].

Thus in the exact two-base interval sieve both its lower bound on m and its allowance for all extra factors hold with FMIN=S. No use is made of the number of primes in H.

Put R=2^32. If r≥R, the pure powers of two in p−1 give an Euler factor at least (3/4)(1+1/R) by the telescoping Fermat product with composite 2^32+1 omitted. Prime factors with p−1=2^a r^j for j≥1 contribute total reciprocal mass at most 2/[3(r−1)] by reduction modulo 3. Factors involving H have the further allowance just proved. At r≥R the ratio φ(m)/m is therefore at least

    (3/4)(1+1/R)(1−2/[3(R−1)]−R/[(R−1)(S−1)]).

This strictly exceeds 3/4+1/(4S) by direct cross multiplication (also checked in the accompanying program), contradicting m≥S. Hence r<R.

For 5≤r≤2^20 the exhaustive interval program with FMIN=S eliminates every prime r, using 82,023 initial bases and 73 refined searches. For larger r the four factors 5,17,257,65537 must divide m. The other pure factors contribute at most 2^(-127) since the next two Fermat numbers are composite. Together with the r-bearing and H-bearing allowances, the reciprocal mass outside the four is at most

    1/(r−1) + 2^(-127) + [r/(r−1)]·2^(-65) < 2^(-19).

If any of the four were missing the lower bound (3/4)/(1−1/R)·(1+2^(-16))·(1−2^(-19)) would exceed the required upper bound (3/4)+1/(4S).

## Digit calculation

Use the notation and Bonferroni argument of unknown-fermat-digit-cover.md. Write ρ₀=(3/4)/(1−1/R), w=1−(φ(m)/m)/ρ₀, and sum B=Σ2^(-a) over all actual p=2^a r+1 dividing m. Setting δ=2^(-127)+[r/(r−1)]·2^(-65), the entire reciprocal sum outside the four mandatory factors is bounded by U≤1/(r−1)+δ<2/r for 2^20≤r<R. The mass from factors other than p=2^a r+1 is at most 1/[r(r−1)]+δ. Further 0<r/R−rw<1/S from 3m≥8rS−1. As in the digit-cover argument, these give

    r|B−r/R| ≤ 1/3 + r/(r−1) + r²δ + 2 + r/S < 4.

For the strict endpoint use r/(r−1)≤2^20/(2^20−1), r²≤R²=2^64, and R/S<2^(-32). In particular, the original closed intervals of radius 5·2^(32−j) on the 12 dyadic blocks still cover every eligible r. All 84,193 screened bases (of 491,518 covered integers) are excluded with FMIN=S, including 1,315 refined searches. Thus every possible r leads to a contradiction. Finally 1−∏(1−1/s)≤Σ1/s≤t/min(H) gives the bound on min(H).

The certificate large-third-prime-certificate.py runs the unchanged two-base interval checker and digit-interval generator with the new total mass threshold. Run it with arguments '65 low' and '65 high'. All bounds use integer or rational arithmetic. The unrestricted derivative of the totient-ratio distribution remains open.
