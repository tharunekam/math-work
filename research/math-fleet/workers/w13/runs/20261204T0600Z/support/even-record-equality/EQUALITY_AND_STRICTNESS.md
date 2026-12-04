# Equality and strict records in both even cases

Write f(m)=m+τ(m) and W=360360. In both possible even cases, arbitrarily large r satisfy W∣n and f(r)=n+2 while an earlier integer has a strictly greater score. There are also actual strict records satisfying the same equality whose proposed endpoint fails because a later predecessor has a higher score.

## Infinite families

For any prime p>3001 use either row of the following table and set n=r+τ(r)−2.

| r | A | B in r=Apᴮ | τ(A) | τ(r) |
|---|---:|---:|---:|---:|
| 350p³⁰⁰⁰⁰ | 350 | 30000 | 12 | 360012 |
| 356p⁶⁰⁰⁰⁰ | 356 | 60000 | 6 | 360006 |

The factorizations 350=2·5²·7 and 356=2²·89 give τ(r)=τ(A)(B+1) by coprimality. The first family has r=2a with a odd and nonsquare. The second has 4∣r and unique prime of odd exponent 89. Its square factor is given explicitly by r=89(2p³⁰⁰⁰⁰)².

Every unit modulo W has order dividing 60. Indeed W=8·9·5·7·11·13, and unit orders modulo its pairwise coprime factors divide 2, 6, 4, 6, 10, and 12, respectively. Both exponents are multiples of 60. Thus pᴮ≡1 mod W, giving n≡A+τ(r)−2=360360 mod W in both rows.

Now take m=r−A=A(pᴮ−1). The following 19 distinct primes ℓ all have ℓ−1 dividing 30000:

2, 3, 5, 7, 11, 13, 17, 31, 41, 61, 101, 151, 241, 251, 401, 601, 751, 1201, 3001.

Since p>3001, Fermat's theorem shows each ℓ divides pᴮ−1. Every product of a subset of those primes divides m, giving τ(m)≥2¹⁹=524288. In both rows A+τ(r)=360362. Therefore

f(m)−f(r)=τ(m)−A−τ(r)≥163926>0.

In particular m<r<n is an explicit strict witness against Good n. Primes p are unbounded, establishing arbitrarily large examples in both even cases.

## Actual strict records with unsuccessful endpoints

The two preceding-index obstructions can also be distinguished from failure at a later index. In each row below f(r)=n+2 and r beats every earlier score. A later predecessor of n still exceeds the budget.

| n | r | τ(r) | Earlier maximizer m | f(m) | First record after r | Its score | Maximum score at r<j<n |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 14414400 | 14414370 | 32 | 14414364 | 14414400 | 14414376 | 14414408 | 14414436 |
| 473152680 | 473152592 | 90 | 473152500 | 473152680 | 473152596 | 473152692 | 473152746 |

Both n are divisible by W. The first r is 2·3·5·41·11719. The second r is 2⁴·11²·19²·677, with 677 the unique prime of odd exponent. In the second row r+4 factors as 2²·3·7·23·37·6619, giving τ(r+4)=96 immediately.

The independent replay uses exact trial division throughout the interval [r−2⌊√n⌋,n). For every earlier positive m below this interval, τ(m)≤2⌊√m⌋≤2⌊√n⌋, so f(m)<r. This proves the reported maximum over the whole earlier range. The complete factorizations and scores appear in TWO_STRICT_RECORDS_REPLAY.json and can be regenerated with verify_two_strict_records.py.
