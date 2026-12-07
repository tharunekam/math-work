# The sharp two-cap envelope at fixed excess

Let M(h,e) be the supremum, over **finite** Rule 30 inputs with exact centered cap height h at time 0, of the cap height at time h+e. The same upper bounds hold in every two-sided orbit. At any ages where the finite supremum is attained, translating a local spacetime cone leaves the upper bound unchanged.

For 1≤e≤8,183 and 10(h+e−1)≥21(2e+18), **M(h,e)=e+J(e)**. The value of J is constant from the starting excess in each row until the next displayed change.

| First excess e | J(e) |
|---:|---:|
| 1 | 3 |
| 2 | 5 |
| 15 | 7 |
| 25 | 8 |
| 79 | 9 |
| 113 | 11 |
| 355 | 13 |
| 467 | 16 |
| 1173 | 17 |

The steps concern the maximum over finite initial rows, with no asymptotic extrapolation to the singleton's cap profile. At e=1, the exact value 4 already holds for every h≥2 without the settlement restriction.

## Upper bound and location of the maximizer

Use the one-sided reduction in CAP-SEPARATION.md. At time h+e a later cap of height k≥e+2 requires a black run of length k−e−1 beginning at q<2e in an eventual moving prefix, and the next two sites must include a black bit. In a phase word v define R(v,q)=L+v(q+L+1), where L is the number of consecutive black bits starting at q. Hence k≤e+R(v,q). The maximum of R at q<2e and over the 16 phases of the unique recurrent orbit of width 16,384 gives exactly the displayed J. All runs through this width have length at most 16, so the required bits lie within the first m=2e+18≤16,384 columns. By CHECKPOINT-SETTLEMENT.md this shorter prefix has settled by the stipulated time D=h+e−1. Every smaller recurrent prefix is a projection of the unique length-16,384 orbit: a finite periodic column prefix always has a recurrent extension, and different projected orbits cannot merge.

The maximizing q can have no preceding black bit in bounds. In fact, whenever v(q−1)=1 we have R(v,q−1)=R(v,q)+1. Take v(q−1)=0 by convention at q=0.

## All phases are accessible under a first cap

Set r=h+2e−1−q. In the original input put black on [−h,r−2], white at −h−1. At r−1 and to its right use the ordinary binary digits, least significant first, of one integer b from the list
\[
1,9,14,17,30,33,34,57,58,66,74,121,146,226,313,530 .
\]
For each such b its first two bits have nonzero disjunction. The initial cap height is exactly h, since r≥h and the cell at −h−1 is white. The first row is zero on [1−h,r−1], with a black at −h and the right-hand wave starting at r. The moving prefix of that right wave is the bit word
\[
w=b\mathbin{\mathrm{XOR}}\big((b\mathbin{\mathrm{div}}2)\mathbin{\mathrm{OR}}(b\mathbin{\mathrm{div}}4)\big),
\]
which is odd in each case. On such a word, truncated to width m, the autonomous left-front map is G(w)=((4w) XOR ((2w) OR w)) mod 2^m.

After 1,076 ticks these sixteen specific words give sixteen distinct states at width 512. There is a unique period-16 orbit at that width; all are already settled. At width 16,384 the same unique period-16 orbit count holds. Thus at all times after the larger settlement bound the sixteen inputs occupy every eventual phase, by projection. For a shorter width m and an earlier D at or beyond its own settlement age, the same conclusion follows by propagating forward to the common later age and then using bijectivity restricted to the recurrent cycle. This proves attainability of the maximizing phase at the requested D, including its spatial offset q.

The left-hand wave launched by the black at −h in the first row reaches e−1 exactly at time h+e. It flips the one-sided predicted bit there: all larger sites agree and a rightmost single discrepancy advances one cell right with certainty by leftmost permutivity. The predicted bit is v(q−1)=0, so the actual bit is black. For each successive j=e−2,e−3,…,−k, the fresh original site j−(h+e) occurs in the output at j by XOR and affects none of the already set sites to its right. All these inputs lie strictly before −h−1. Choose them successively to make the required black core. The right fringe already matches by the definition of R. The same right word forbids a cap of height k+1, and −h−1 remains white, so both heights are exact. All unused input sites can be white. This proves the matching lower bound.

The distinct 512-bit projections, width-16,384 phase period, every staircase entry, and ten actual finite witness seeds at first height 800 are reproduced by check-envelope.mjs. For example, the second heights are 19 at e=14, 22 at e=15, 31 at e=24, and 33 at e=25. The output includes the entire seed bitstring encoded in hexadecimal and the index of its origin. The complete recurrence and independent whole-state checks for the needed orbit and settlement premises are in check-settlement.mjs.

## The sharp immediate bound at all heights

There is a shorter construction for e=1 and every h≥2. The original [−h,h] is solid black, −h−1 is white, and h+3 is black precisely when h is even. On the first row the left and right components have respective front positions −h and h+1; at age h+1 their fronts stand at 0 and 1, with disjoint interiors. The right component's first four moving bits at that age are 1101. Indeed offsets 0,1,2 settle to 110 within two ticks, the fourth toggles thereafter, and at age two of that wave its bit equals the original bit at h+3. Thus sites 1,2 and 4 are black and site 3 white.

Take the four original exterior bits at −h−2,…,−h−5 in decreasing site order from this table:

| h mod 8 | Four bits |
|---:|:---|
|0|0100|
|1|1101|
|2|0110|
|3|1110|
|4|0101|
|5|1100|
|6|0111|
|7|1111|

At the right boundary of the left component, the moving five-bit register evolves by u ↦ u XOR ((2u) OR (4u)) mod 32. Its cycle through the all-black target 31 is 31,1,7,25,15,17,23,9. Applying the table in the first update produces the required inverse phase at age one. Therefore sites −4,…,0 are black at the later age, while sites 3,4 give the exact height-four fringe. The direct physical verifier checks every h from 2 through 1,000.
