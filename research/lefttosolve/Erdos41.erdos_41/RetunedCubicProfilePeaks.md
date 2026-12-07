# Two field extensions reduce the all-rank height cost of a cubic peak

Let τ=(sqrt(29)-3)/2 and b=6+τ=(9+sqrt(29))/2=7.1925824…. A finite B₃ prefix with N sites and height V≤C N⁵ can be extended to a cubic-density peak, with every intermediate k-th site bounded by O_C(k^b). Both stages extend, simultaneously, any old B₃ companions in the same bounded range. Only the first constant depends on C. The cubic peak has an absolute constant. Relative to the one-stage construction in [FourLevelRobustDensity.md](FourLevelRobustDensity.md), this improves the uniform counting exponent 4/29 to 2/(9+sqrt(29)).

## An intermediate field of degree four

Take a prime P between N^τ and 2N^τ and set q=P⁴. Use the four coefficient basis and high word H(t) from the earlier construction. Its first i parameters give i distinct possible sites with H bounded by O(iP) for i≤P, by O(iP²) for P<i≤P², and by O(iP⁴) for P²<i≤P⁴. The third-moment word remains smaller than B⁴ for B=12P. Replace the old marker D=B⁴ by D=B⁴+V+1. New sites are 3D+C(t³)+12D H(t); the marker disjointness, no-carry argument and Newton proof work literally as before. Since 4τ<5, D≤O_C(N⁵). At k=N+i the costs in the three ranges satisfy, respectively,
```
O_C(N⁵ i P)   ≤ O_C(k^(6+τ)),
O_C(N⁵ i P²)  ≤ O_C(k^(3+5/τ)),
O_C(N⁵ i P⁴)  ≤ O_C(k^(3+5/(2τ))).
```
For example in the second range P≤k and N⁵≤k^(5/τ). The identity τ²+3τ=5 makes the first two exponents equal. At the end, rank N'≥P⁴ and height V'≤O_C(N⁵P⁸)≤O_C((N')^(2+5/(4τ))). Omitting the last site to obtain an even number of fresh sites changes neither estimate (N≥1).

## A prime field finishes the reset

Choose a prime Q in [V'+5,2(V'+5)] and radix B'=12Q. Use Q sites
```
3D'+[t³]_Q+12D' ([t²]_Q+B't),  0≤t<Q,   D'=12Q.
```
Separation by the number of fresh sites and Newton identities in F_Q prove B₃. The first i parameters give i physical sites below O(i Q²), the final Q sites lie below O(Q³), and the final rank is at least Q (also after omitting the largest site). Every intermediate rank k≥N' therefore has height
```
O_C(k^(5+5/(2τ))) ≤ O_C(k^b).
```
Indeed, 5+5/(2τ)=(13+τ)/2 <6+τ since τ>1. The terminal density bound is absolute. For signed companion seeds translate the whole collection by a common V before a stage and undo that translation afterwards. The translated old prefix height is at most 2V and all new actual values exceed V. This procedure needs boundedness of each individual B₃ companion, independently of the size or additive structure of their union.

## Two applications with all-rank control

First alternate these double resets with the ordinary half-overlap forcing pairs of [UniversalHalfTransversals.md](UniversalHalfTransversals.md). The forcing always restarts at an absolute cubic peak and returns to O(k⁵) with uniform constant. This gives simultaneously positive cubic upper density, a_k=O(k^b), and exact half-overlap robustness for arbitrary finite grafts, including the full family of freely chosen post-activation transversals.

Second, one can retain every profile from [FullTwoDilateProfileSimplex.md](FullTwoDilateProfileSimplex.md) on the same row as the positive cubic peaks. After a peak run a single long dominant profile batch, with all slowly increasing label and chain factors bounded by (log(N+2))^(1/4) at its starting rank N as in that proof. At the end the height is ≤O(N_new⁵ log(N_new+2)). Apply the two resets above. Even with this logarithmic loss, the first reset has height O(k^b log(k+2)), the terminal height V' has only the same first power logarithm, and the second reset has cost O(k^(5+5/(2τ)) (log(k+2))²). The strict exponent saving in the prime reset absorbs its logarithm. Thus a_k=O(k^b log(k+2)) and in particular a_k=O(k^(29/4)), with the exact full limiting simplex, positive cubic peaks and simultaneous half-density companions. At reset steps partition sorted fresh sites in consecutive pairs to keep independent transversals at half density. Reset endpoints can add cluster points, but the universal overlap inequality puts every such point inside the same simplex, and the dedicated profile-batch endpoints realize its entirety. Distinct nonnegative eventually omitted labels scheduled at those endpoints are automatically permanently excluded by one of their adjacent forced pairs. This concerns upper cubic peaks. The known positive all-height exponent here is strictly below the exponent of Erdős 41.
