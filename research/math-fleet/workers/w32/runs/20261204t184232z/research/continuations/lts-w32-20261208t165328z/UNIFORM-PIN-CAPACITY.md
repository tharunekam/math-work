# Uniform bound on the number of potentially nonunique points (research only)

Retain the setting of COMMON-IDEAL.md, including arbitrary disjoint masks A,B within the squarefree split-norm disk S. At pin a let U=N(a)/q and Z=product of p|q for which a=0 modulo p. Then Z|U. Write D_q(R)=#{d:d|q, 1<=d<=R}. Let R=4TU².

At each p not dividing Z the nonzero pin chooses one of the two isotropic lines. Every b in S can be assigned one line at each p; when b is full and a is not, assign the pin's line, and when both are full choose either. With these choices, at all p outside Z the product of flipped lines is precisely the intrinsic conflict C(a,b), which is independent of the chosen representation. At p|Z there are at most 2^omega(Z) choices of line. A point with a repeated distance label at a must have C(a,b)<=R by the common-ideal theorem. Therefore all such b lie in a union of at most

    2^omega(Z) D_q(R)

Gaussian principal ideals, each of norm q. The ideals are obtained by selecting one prime over each p|q, and their intersection with S consists of gamma w where N(gamma)=q and 0<N(w)<=T. There are at most (2 floor(sqrt(T))+1)^2-1 <= 9T such w, for T>=1. No independence assumption on the masks or exactness claim for this union count is needed. Consequently the number of actual points whose labels repeat is at most 9T 2^omega(Z) D_q(R), uniformly in q. Since all other points have distinct labels,

    K >= n - 9T 2^omega(Z) D_q(4TU²).

The right hand side may be negative; one can combine with K>=0. In particular D_q(R)<=R and 2^omega(Z)<=sqrt(Z)<=sqrt(U), since all prime factors are at least 5. Hence

    K >= n - 36 T² U^(5/2).

For a unit pin U=1, K>=n-36T², even if the word pattern has arbitrary wildcards in the opposing set. For any pin U<=T, K>=n-36T^(9/2). In a balanced family with n tending to infinity and K=o(n), the radial budget must satisfy T>=((1-o(1))n/36)^(2/9), or T>=sqrt((1-o(1))n/36) if some pin is a unit. These are polynomial radial-budget requirements in the number of points, not just bounds on individual primes. For m=floor(n/H) and K small compared to n, the same necessary condition applies at every pin on the smaller side. If its minimum U is smaller, the sharper bound is K>=n-36T² U^(5/2). This does not give an actual upper bound or establish the fixed-proportion certificate.

An optional asymptotic strengthening of D_q(R) uses that every such d is a sum of two squares: the classical Landau-Ramanujan count is O(R/sqrt(log R)). No analytic estimate is needed for the elementary displayed results, and no uniform onset is claimed for a stronger bound.

Proof audit: the Gaussian ideal selection is valid even if b is zero at some primes, because both split factors then divide b; choose whichever is needed to match the pin. Different selected ideals may intersect, which only decreases the actual count. The count concerns all repeated points (not just number of repeated labels), so every point outside the union has a label unique among ALL opposite points. The use of 9T follows from (2 sqrt T+1)^2-1=4T+4sqrt T<=8T, with the looser 9T retained for simplicity. The bounds do not require the palette to be primitive. They are ordinary proof results, not kernel verified.
