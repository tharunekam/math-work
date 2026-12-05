# A sharp two-input bound and the complete 1/25 equality language

Let D read the absolute differences of adjacent decimal digits, and put K(x)=Q D(x)−P x with integer coefficients. Suppose Q≡25 modulo 50 and 5 does not divide P. For each positive decimal length L and each integer k, at most **two** positive L-digit inputs have K(x)=k. Consequently at most 2·|I| L-digit inputs can have K(x) in any specified finite set I of integers. The bound is uniform in P, Q, L and the carries being tested.

If x ends in a then k≡−Pa modulo five. There are at most two candidate digits a. Once a and k are known, a preceding digit b must satisfy
```
k+Pa−25a ≡ 5(5−2P)b  (mod 50).
```
Indeed the append rule gives k+Pa=10K(previous)+Q|a−b|. The previous carry is −Pb modulo five, while the jump has the same parity as a+b. The coefficient 5−2P is a unit modulo ten, so the previous digit b is unique. The append rule then determines the previous carry as an integer. Iterating recovers at most one word at the specified length per terminal digit. For (P,Q)=(u²,v²) with 5|v and coprime odd u,v, the W125 Lean theorem proves the physical predecessor uniqueness used here.

The upper bound of two is best possible for every L≥2. With P=1 and Q=25, the two inputs 10 and 35 have the same carry, namely 15. For L≥3 prepend any positive (L−2)-digit prefix ending in 2 to each of them. The two boundary differences are |2−1|=|2−3|=1, so the high parts of both transforms agree. The inputs differ by 25 and the transformed values differ by one. The carries still coincide.

## Exact equality at the slope 1/25

Every positive solution of 25D(m)=m belongs to exactly one of the following two decimal families, where juxtaposition means concatenation and the exponent counts copies of the four-digit word.

- 325 followed by k copies of 5325 for k≥0.
- 5325 repeated k+1 times for k≥0.

For the proof, the terminal carry is zero and the terminal digit must be 0 or 5. Tracing (digit,carry) backward from (0,0) stays there forever, so it cannot reach a positive initial digit. From (5,0) the entire backward orbit is the cycle
```
(5,0) → (2,−7) → (3,−3) → (5,−5) → (5,0).
```
A positive first digit b has carry −b. Exactly the third and fourth vertices of this cycle qualify. Starting the word at one of them, after any number of trips around the cycle, gives exactly the two families above. Reversing the valid transitions shows that every displayed word has carry zero. In particular fixed-carry growth up to length L can be of order L, while the theorem allows at most 2L. This is an exact word classification. The earlier W109 accumulation analysis already identified a repeating 5325 word with limiting ratio 1/25.

These families contain no positive simultaneous triangular pair. In fact m=T(n)=25T(j) implies (5(2j+1)−(2n+1))(5(2j+1)+(2n+1))=24. The positive even factor pairs (2,12) and (4,6) leave only n=j=0 after imposing the centered indices. This distinction prevents treating arbitrary input words as solutions of A087597.

Run `node verify_fibres.js` for the digit-code check, the complete reverse orbits, the explicit collision witnesses, and finite checks of the two word families. Exhaustiveness for all widths follows from the two finite reverse orbits, not from the sample range.
