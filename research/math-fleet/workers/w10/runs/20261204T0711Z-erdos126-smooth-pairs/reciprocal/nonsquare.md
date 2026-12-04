# Two positive constructions from nonsquare product matches

Let X,Y be sets of positive rationals with x>y for all x∈X,y∈Y. Suppose all x−y are rational S-units for a finite prime set S. Fix a positive nonsquare rational D and put R={x∈X:D/x∈Y}. In particular every r∈R exceeds √D. No squareclass on the two original sides is required.

## A second measurable product fiber

For a pair r,s∈R put H=(rs+D)/(r+s). An unordered pair may repeat a member. If k different unordered pairs have the same H, they yield k distinct positive integers whose vertices and pair sums have all prime factors in S∪{2}. The fiber can be found entirely from the original rectangle by grouping products xy and then rational numbers (rs+D)/(r+s). Each r in a fixed fiber has at most one partner because (r−H)(s−H)=H²−D>0. In fact √D<H<min(r,s).

For the proof let z(r)=(r+√D)/(r−√D)>1. Its quadratic conjugate is its inverse. The values satisfy z(r)z(s)=z(H), so a common H gives the same product c for all partners. Write i′ for the partner of i. The rectangle identity gives

    R_ij=(z_i+z_j)²/(z_i z_j)
        =4(r_i−D/r_j)(r_j−D/r_i)/[(r_i−D/r_i)(r_j−D/r_j)].

This is a positive rational S∪{2}-unit, including at i=j. Set ℓ=1+1/c, so its conjugate is cℓ. Then A_i=ℓ(z_i+c/z_i)=ℓz_i+conjugate(ℓz_i) is a positive rational. It takes the same value exactly on the two elements of one partner orbit, counting a fixed point once. Indeed z_i are distinct and the sum and product of the two elements determine their unordered pair. One may compute the same list up to a common positive rational factor using

    B(r)=[H(r²+D)−2Dr]/(r²−D).

This follows by taking the trace of 2H(r+√D)²/[(H+√D)(r²−D)], giving A=4H B/(H²−D).

The additive factorization is A_i+A_j=ℓ(z_i+z_j)(z_i+z_j′)/z_i. It gives a purely rational identity

    [(A_i+A_j)²/(A_i A_j)]² = R_ij² R_ij′² / (R_ii′ R_jj′).

The right side is an S∪{2}-unit. Thus (A_i+A_j)²/(A_i A_j) is a rational unit at every outside prime. At such a prime, unequal vertex valuations would give the smaller valuation for the sum, contradicting the displayed identity. Every A_i and every pair sum therefore has the same valuation at that prime. Divide by one vertex and clear the remaining S∪{2}-supported denominators to get the required integers. The one-vertex case is immediate.

In particular, k can be bounded without selecting pairs in advance. If m=|R| and the number of different values of (rs+D)/(r+s) on unordered pairs is at most Km, some fiber has at least m(m+1)/(2Km)=(m+1)/(2K) members. A sufficient two-stage criterion therefore consists of smooth positive X−Y, many representations of a rational product D, and few products on the resulting real norm-one torus. None of these steps presupposes an integer clique. No growth estimate for the second-stage fiber on known smooth rectangles follows from an estimate for the first one alone.

## Reflection on the short side

Suppose instead all x+y are also S-units. Every x²−y² is then a positive S-unit. For any rational product xy=D>0 the corresponding products of x² and y² are automatically squares D². The previous split matching theorem applies to the rectangle X²−Y². It returns all m=|R| vertices, with rational representatives w_i=(r_i²+D)/(r_i²−D). Equivalently,

    w_i+w_j=2(r_i−D/r_j)(r_j+D/r_i)/[(r_i−D/r_i)(r_j−D/r_j)].

For i=j this also gives 2w_i as an S∪{2}-unit. Thus common denominator clearing directly produces the positive integer set. This reflection criterion applies also when D is square. In particular a positive bi-signed rectangle X±Y supported in S with |X|,|Y|≥N and |XY|≤KN yields at least N/K vertices at cost |S|+1, with no squareclass-density loss. It does not assume or imply that existing long/short rectangle results provide such bi-signed examples.

The bounded direct census in nonsquare_check.py first specifies Y and a cutoff independently, then takes all x in the displayed interval for which the required differences are smooth. It groups every nonsquare product and the second rational fiber. On the interval example Y={1,…,300}, 301≤x≤900, cutoff 997, D=35,200 and H=280 produce three partner orbits (352,880), (400,640), (440,550), yielding primitive integers 4,277, 4,347, 4,563. On the same prescribed grid the reflection method has 18 verified vertices at D=55,440. The difference-only input here has all entries below the cutoff, so these examples check the two constructions rather than indicate a prime saving. Every indicated pair sum and the rational identity above were separately evaluated in the program. There were 13 prescribed cases overall.
