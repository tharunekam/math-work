# Triangular decimal prefix extensions in A087597

Write T(n)=n(n+1)/2 and let D take absolute differences of successive digits, in their displayed order. A single decimal digit has image zero. Use standard decimal notation for a positive parent. Zeros at the start of an appended block count toward its prescribed length.

## Exact gap for appending an even number of digits

Let q=10^s with s positive and X=2n+1. A triangular integer occurs in the interval [q²T(n),q²(T(n)+1)) if and only if 2X<7q.

Indeed, if q²T(n)+B=T(m), the odd integer x=2m+1 satisfies x²−(qX)²=8B+1−q². The smallest odd integer above the even center qX is qX+1. The associated remainder is B₊=(q²+2qX)/8, an integer because qX+1 is odd and (qX)²−q²=q²(X²−1) is divisible by 8. It lies in the interval exactly when 2X<7q. If this inequality fails, all larger odd roots overshoot. The largest smaller odd root qX−1 has remainder B₋=(q²−2qX)/8<0, so all smaller positive roots undershoot.

If T(n) has L digits and a triangular extension has L′ digits with L′−L=2s>0, the criterion gives L′≥2L−1. In fact n<7q/4 gives T(n)=(X²−1)/8<49q²/32<10q², hence L≤2s+1. All positive triangular prefixes of any fixed decimal word of length M split into their odd and even length classes. The even lengths at least double, and the odd lengths minus one at least double after the first nonzero value. For M≥2 there are at most 1+floor(log₂ M)+floor(log₂(M−1)) triangular prefixes.

Conversely, every triangle with even length L=2s has a triangular extension of length 2L, given by index m=(qX)/2. Since T(n)<q², X²=8T(n)+1<8q², giving 2X<7q. Iteration yields an infinite decimal word with triangular prefixes of lengths L,2L,4L,… .

## Classification of three consecutive term prefixes

Suppose positive decimal integers A, 10A+i, 100A+10i+j are all triangular, with i,j each a digit. For the two-digit extension the gap theorem has q=10, forcing n≤16 for A=T(n). Exhaust the sixteen indices and one hundred suffixes with the integer test 8z+1 is an odd square. Exactly three rows survive.

| A | One appended digit | Two appended digits | D of the three columns |
|---:|---:|---:|:---|
|1|10|105|0,1,15|
|1|15|153|0,4,42|
|6|66|666|0,0,0|

Thus the first and third rows are precisely the triples of positive A087597 terms under two successive one-digit extensions. No quadruple can occur since the last two terms of either row are not the first two terms of any row. A separate Pell enumeration concerns pairs, for which the finite n≤16 cutoff does not apply.

The graph on positive A087597 terms with a directed edge A→10A+d has no branching. If A≥5 then any triangle in [10A,10A+9] has index at least 10 because T(9)=45. The gap to its successor is therefore at least 11. For A below 5 the only positive triangular parents are 1 and 3. The triangular candidates after 1 are 10 and 15, of which only 10 has triangular difference. The only triangular child after 3 is 36 and its difference 3 is triangular. A positive child has a unique possible parent obtained by deleting its last digit. Thus all components are singletons or single edges, apart from the two listed three-vertex paths.

## A constraint on simultaneous input and output extension

Let A=T(n)>0 with D(A)=T(j). Suppose A′=q²A+B=T(m), 0≤B<q², and D(A′)=T(h). Write C=D(A′)−q²D(A). Then C consists of 2s digits, padded to width, obtained from the last digit of A followed by the appended block B. In particular its second digit is the absolute difference of the first two digits of the padded B. Set X=2n+1, Y=2j+1, u=(2m+1)−qX, v=(2h+1)−qY. The exact arithmetic identities are

    2qXu + u² − 1 = 8B − q²,
    2qYv + v² − 1 = 8C − q².

At least one of the absolute values on the left is at least q²/25. Otherwise B/q² and C/q² both belong to (0.12,0.13): each padded block would begin with the digits 1,2. For a B beginning with 1,2, the second digit of C is 1, whereas C beginning with 1,2 requires 2. In particular, for a fixed parent A, every unbounded sequence of such extensions has max(|u|,|v|) bounded below by a positive multiple of q. This excludes the possibility that both normalized odd indices converge to those of the parent.

## One-digit extensions through 2,000 parent digits

If A=T(n)>0 and 10A+d=T(m) for a digit d, their odd roots x=2m+1 and y=2n+1 solve x²−10y²=K with K=8d−9. The map (x,y)→(19x+60y,6x+19y) preserves K, positivity and oddness. Its inverse is (19x−60y,19y−6x). When y²>37|K| both inverse coordinates are positive: squaring the first comparison gives 10y²+361K>0, and squaring the second gives y²−36K>0. Whenever the inverse coordinates are positive, the second is smaller than y because 19x>60y implies x>3y. All positive odd solutions therefore lie in the disjoint forward orbits of the finite seeds y²≤37|K| with nonpositive inverse x or y. This proves completeness of the following computational window and does not require a fundamental-unit assertion.

For A<10^2000, the ten suffix digits give respectively 1900, 633, 0, 1266, 0, 1267, 2532, 0, 0 and 0 positive triangular parent/child candidates. Exact integer tests of D(A) and D(10A+d)=10D(A)+|A mod 10−d| leave exactly (1,10), (10,105), (3,36), (6,66) and (66,666). The cutoff on the parent allows a child of up to 2001 digits. Run `python one_digit_extensions.py 2000` to obtain the seeds and survivors grouped by suffix digit.

These statements give obstructions and constructions for decimal extension. Infinitude of A087597 remains open.

