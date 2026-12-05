# Every ratio greater than nine eighths among consecutive admissible shifts

For consecutive distinct admissible sums a<b of the form F_s+F_t², the inequality 8b>9a holds precisely for two infinite families and seven further pairs.

* For k≥3 the first family is (F_(2k)−F_(k−1)², F_(2k)+1).
* For k≥3 the second is (F_(2k+1)+F_(k−1)², F_(2k+1)+F_k²).
* The remaining pairs are (2,3), (3,4), (4,5), (5,6), (6,7), (12,14), (22,25).

The exact limsup along adjacent pairs after deleting the first family is (7+√5)/8. All other sufficiently large ratios are at most 9/8, which is strictly smaller.

## The second family consists of actual consecutive shifts

Let C=F_(2k+1), A=C+F_(k−1)², B=C+F_k². The alternative identity A=F_(2k−1)+F_(k+1)² follows from F_(2k+1)=F_k²+F_(k+1)² and F_(2k−1)=F_(k−1)²+F_k². At least one representation of A has an odd Fibonacci term, and B is always admissible. If t≤k−1, then s≤2k+1 puts the shift at most A, while s≥2k+2 puts it at least B because F_(2k)≥F_k². If t=k, then s≤2k gives a shift at most A because A−F_(2k)−F_k²=2F_(k−1)². All s≥2k+1 give at least B. If t=k+1, s≤2k−1 gives at most A by its alternative expression, whereas s≥2k gives at least B because F_(2k)+F_(k+1)²−B=F_k F_(k−3)≥0. Finally t≥k+2 gives F_t²≥(F_k+F_(k+1))²>B. Thus the entire open interval (A,B) lacks even unrestricted shifts.

## Exhausting all other adjacent pairs

Use both chains in RATIO-CLASSIFICATION.md, inserting F_(2k−2)+F_(k+1)² just before the last point of the even shell. Its indices never both have even Fibonacci values. With x=F_(k−5), y=F_(k−4), the coefficient rows of 9L−8U in x²,xy,y²,1 are as follows.

| Shell | Consecutive rows |
| --- | --- |
| Even | (13,36,23,9), (−2,8,19,0), (9,32,24,0), (3,6,5,0), (6,16,13,0), (25,74,53,−8) |
| Odd | (2,14,17,9), (−2,−22,−30,0), (19,76,74,0), (−26,−92,−81,−8) |

For k≥6, y≥x≥1. Substitution y=x+z with z≥0 proves strict positivity of all six even margins and the first and third odd margins. The other two odd margins are strictly negative. Those are exactly the two families of actual adjacent shifts. Positive forward differences verify that both chains increase. Every adjacent pair of actual shifts must occupy one interval of the chains. Enumerating the 55 index pairs sufficient below F_12+1=145 leaves exactly the seven stated exceptions after removing the two infinite families. The attached script checks all these facts and prints every coefficient and integer case.

The first family has limiting ratio (5+√5)/6. By Binet's formula the second family has limiting ratio (1+1/(φ√5))/(1+1/(φ³√5))=(7+√5)/8, where φ=(1+√5)/2. Since (7+√5)/8>9/8 and the two families exhaust all sufficiently large ratios exceeding 9/8, the asserted second supremum limit follows.

Run `node ratio-nine-eighths.js` to reproduce ratio-nine-eighths.json. This is a mathematical proof plus an integer certificate. A whole-theorem Lean receipt has not yet been obtained.
