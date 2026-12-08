# A dominant prime factor of the index

Let D=278460 and write the index as k=tq, with t positive and q prime. Put p=Dk+1. For every scale d dividing Dk with 5 dividing d, its trial denominator is x=(Dk+d)/5. Its two tests use m=5x−p=d−1. No primality of p, mask, or nested hypothesis is required below.

## All divisors for one scale

Suppose d=sq with s dividing U=Dt and 5 dividing s. Write u=U/s and C=(U+s)/5. Then x=Cq and m=sq−1. Every divisor a of Cq either divides C or equals qe for some e dividing C, even if q divides C. Multiplication by s carries either type to a positive representative A≤sC modulo m. Also p≡u+1 modulo m. Thus either trial divisibility for a,b would require m to divide some positive A+B or A+(u+1)B. Both are at most (u+2)sC. When q>(u+2)C the latter bound is strictly below m because s≥5.

## Two simultaneous conclusions

1. For the 72 choices d=s₀k with 5|s₀|D, put s=s₀t. The quantity (u+2)C equals t(D/s₀+2)(D+s₀)/5 and is at most 3101765942t. Hence if q>3101765942t every one of these denominators fails for *all* divisor pairs.
2. Every d dividing Dk either divides Dt or equals sq for some s dividing Dt. A prime q above (55692t+1)(55692t+2) exceeds 5, so 5|d implies 5|s in the second case. For 5≤s≤U the maximum of (U/s+2)(U+s)/5 is exactly (U/5+1)(U/5+2), attained at s=5. Indeed it suffices to compare U²/s+2s to U²/5+10; after multiplication by 5s the difference is (s−5)(U²−10s)≥0. Every scale d outside the smaller divisor list for Dt therefore fails for all divisor pairs. The remaining d|Dt are unrestricted.

## Size of the index sets

The first criterion is equivalent to q>√3101765942·k^(1/2). The second is sandwiched between two tests q>c·k^(2/3) with fixed positive constants c because 55692²t² ≤ (55692t+1)(55692t+2) ≤ 55694²t². The natural densities among all positive integer indices are respectively log(2) and log(3/2). No relative-density conclusion is asserted within the primes p or the surviving 25-mask indices.

Here is a derivation using Mertens' theorem on prime reciprocals. For 1/2≤a<1 and either fixed c>1 of interest, the count of k≤X with a prime factor q>c·k^a has lower bound Σ_{cX^a<q≤X} floor(X/q). The counts in this sum are disjoint for large X. Their sum is X log(1/a)+o(X), since the floor errors total at most π(X)=o(X). For ε>0, discard k≤X^(1−ε), an o(X) set; every remaining k counted satisfies q>c X^(a(1−ε)). The corresponding sum of floors gives upper density at most log(1/[a(1−ε)]). Let ε decrease to zero.

The accompanying direct divisor replay uses the least prime above each bound for 17 cofactors from 1 through 1024, factors the exact denominator, and checks the complement of its entire divisor residue set for both weighted sums. It checked 4436 scale choices and 819796 actual divisor entries. The conditional obstruction concerns these scale-derived denominators. Other bounded x, and the smaller menu in item 2, remain available to the original problem.
