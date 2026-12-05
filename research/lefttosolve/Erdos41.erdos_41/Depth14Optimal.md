# Exact fourteen-term cubic deadline for integer B₃ rows

Let d_k be the minimum of max a_i/i³ over strictly increasing k-term rows of natural numbers with unique unordered triple sums, repetitions allowed. Indices begin at one. Then d₁₄ = 1297/2197. A minimizing row is

    0 1 4 26 38 83 126 300 393 546 769 1007 1297 1566

The maximum occurs at i=13. Direct enumeration gives 560 distinct triple sums, equal to binom(16,3). Every candidate row may be translated to have first term zero without increasing the objective. Under the strict bound 1297/2197 each entry must satisfy a_i ≤ floor((1297 i³−1)/2197). Two exhaustive searches enumerate all increasing, normalized B₃ rows subject to these ceilings. They agree at every depth and give zero rows at depth 14. The full level counts, commands, source hashes and timings are in depth14.json.

## First enumeration

For an old B₃ row P and x>max P, the possible new triple sums are x+2P, 2x+P and 3x, where 2P denotes the set of pair sums. The first two classes must avoid the stored set 3P of old triple sums. The class 3x is larger than all others. The sums within each class are distinct by the Sidon property of P. If x+u+v = 2x+w, padding u+v=x+w with a common element of P produces an equality between x+2P and 3P, which the first test already rejects. This proves that the acceptance test is exact. The empty row is handled directly. The first implementation keeps the old triple sums in a bitset and the old unordered pair sums in a vector. When optimizing it maintains the objective as an exact rational and reduces the ceilings only after finding a complete witness.

## Independent enumeration

The second implementation stores only old unordered pair sums 2P and positive ordinary differences P−P, plus a harmless zero bit. It detects conflicts with the class x+2P as follows. Such a conflict has the form x+u+v=a+b+c; equivalently for some a in P the positive integer x−a belongs to (2P)−(2P). The verifier constructs the nonnegative part of this difference set by right-shifting its 2P bitset for each old pair sum and OR-ing the results.

A conflict with the class 2x+P is equivalent to 2x−(a+b)=c−v for old elements a,b,c,v. The left side is positive since x>max P. The verifier tests this against its ordinary-difference bitset for every old unordered pair sum a+b. These two tests suffice by the preceding collision analysis. The verifier never stores an old triple or consults a triple-sum table. As calibration it reproduces every level count of the earlier inclusive 57/100 row, and agrees with direct enumeration of all unordered triples at twelve smaller parameter settings.

The certificate concerns a finite search. Proving the open root statement would require unbounded d_k (or ruling out all fixed cubic deadlines by another argument).

## Uniqueness and a strict increase at depth fifteen

The numerator 1297 is coprime to 2197=13³. Equality in any coordinate a_i/i³ therefore forces 13∣i. At depth 14 the unique possible equality index is 13 and the term there equals 1297. An additional search preinserts this forced point together with 0 and exhausts the *inclusive* ceilings at each of the other positions. When proposing x before the preinserted point, its checks also compare 3x with old triple sums, since x can be smaller than the current maximum. The remaining cross-class collisions reduce by padding as above. Precisely one 14-term row survives, the row displayed above; its first legal 15th entry is 2704 and the inclusive ceiling at that index is 1992. Thus d₁₅>d₁₄. More explicitly d₁₅≥405/686, since this is the smallest fraction of the form a/i³ strictly exceeding 1297/2197 with 1≤i≤15. The fixed-point search is recorded in fixed_anchor.cpp.
