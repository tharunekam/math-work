# One binary length of prime-label loss

Write c = √2−1 and w(k) = floor(log₂(k+1))+1. For every volume schedule with k²/2 ≤ V(k) ≤ k²+k, set L(k)=floor(cV(k)−w(k)) and D(k)=floor(cV(k)−5w(k)−6) for active heights k≥256. Each pair satisfying V(s) ≤ L(k)+L(s) obeys 2(L(k)+L(s)) ≤ V(k)+D(k).

For k≤4s, w(k)≤w(s)+2. The original critical transfer charges (3+c)(w(k)+w(s)), at least 5w(k)+6 because w(k)≥9. For k>4s, (V(s)≤s²+s) and V(k)≥k²/2 yield the needed margin directly. The exact floors differ by 4w(k)+6. Consequently the complete height table times the label count and the factor 16 still fits in 2^L whenever L≤k². The prime denominator and both height summations are included.

The proof applies to square and triangular schedules and requires neither monotonicity nor smoothness of V for the pair estimate. The integer replay checked 30,056,326 eligible pairs through height 4096, including an alternating extreme schedule. The smallest observed slack in the collision exponent was 12. A new prime survivor set using the enlarged label limits still needs its separate construction and checker receipt.
