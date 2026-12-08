# Short integer proof and exact multiplicities

The W47 archive already contains the unconditional classification and a successful Lean 4.33.1 proof. The original mathematical record is 681511bdf83e0f4f845acdee080c40326decf285; the pinned native source is 91a86b4f4938f178f3fa98cbe7221bc76b81fda5 in ../../shift-collisions/formal/classification-native.json. Its Nat.fib interface is NatFibCollision.oriented_exact. That version begins the families at t=6 and lists nine unrestricted smaller collisions. Four of those nine are regular at t=4,5, so beginning the same two families at t=4 leaves exactly five isolated pairs. The prior admissible multiplicity correction agrees. The work here independently verifies the classification and applies it to additional domains. The newly queued native job checks only this alternate proof implementation.

Assume F_i−F_s=F_t²−F_j² with i>s≥2 and t>j≥2. Write D=F_t²−F_j² and D₁=F_t²−F_(t−1)². For t≥6 put k=2t−5, a=F_(t−3), b=F_(t−2), so 0<a<b<2a. Three elementary identities give all necessary bounds:

    D₁ − F_(k+2) = b²−a² > 0,
    2F_(k+1) − D₁ = b(2a−b) > 0,
    2F_(k+2) − F_t² = a² > 0.

Indeed F_(k+2)=b²+(a+b)², F_(k+1)=b(2a+b), F_(t−1)=a+b and F_t=a+2b by the Fibonacci addition laws. Also D₂=F_t²−F_(t−2)²=F_(k+3). The ordering of j gives D=D₁, D=D₂, or D>D₂ according as j=t−1, j=t−2, or j≤t−3.

One must have k+3≤i≤k+5. For i≤k+2 the ordinary difference is at most F_(k+2)<D₁. For i≥k+6 its minimum is F_(i−2)≥F_(k+4)≥2F_(k+2)>F_t². For the remaining three ordinary indices the following complete comparisons settle s.

* For i=k+3 the ordinary difference is below D₂. If s≥i−2 its maximum is F_(i−1)=F_(k+2)<D₁. If s≤i−3 its minimum is 2F_(k+1)>D₁. This excludes all j.
* For i=k+4 the ordinary difference at s=i−1 equals F_(k+2)<D₁. At s=i−2 it equals D₂, so j=t−2. For s≤i−3 it is at least 2F_(k+2)>F_t².
* For i=k+5 the difference at s=i−1 equals D₂, so j=t−2. At s≤i−2 its minimum is F_(k+4)≥2F_(k+2)>F_t².

This proves the two families for every t≥6. For t=3,4,5 one has i≤12: if i≥13 then F_i−F_s≥F_(i−2)≥F_11=89>25≥F_t². Enumeration yields the two families when t≥4 and the five exceptions in complete-classification.md. The argument uses only strict monotonicity, doubling and the Fibonacci recurrence. Its separate integer-cell checker has 1,122 positive and 1,187 negative cells and exactly the same three surviving cells as the algebraic-number method. The short proof above removes all need for these 2,312 checks.

## Exact effect of the original parity rule

No offset has three representations. Indeed, at maximum squared index t>5 all collisions require the other squared index to be t−2 and the sum uniquely determines its ordinary index. For t≤5, the four regular sums 14,22,38,59 and the five exceptional sums 6,9,12,17,30 are all distinct. Keep the original rule that at least one Fibonacci number in each representation be odd. The only isolated collisions that survive on both sides are 9,17,30. Of the two regular families at a fixed t, the family i=2t−1 survives exactly when t≡1 (mod 3), and the i=2t family always survives. Their common offsets are F_(2t−1)+F_(t−2)² and F_(2t)+F_(t−2)² respectively. Counting these terms up to H and the three isolated exceptions counts the exact loss between indexed pairs and distinct original offsets, for every H. Since both regular offsets grow on the scale φ^(2t), the number of repeated admissible offsets is (2/3)log_φ H+O(1), split equally to leading order between the two parities. Every remaining admissible offset has exactly one representation by the two Fibonacci terms.

independent-shell-multiplicities.js enumerates the original sum pairs and independently generates the classified collisions, checking the actual pair indices and excluding triples. On the four concrete complete input domains the losses are 129,235,460,950. At the 298-digit root exactly 475 even and 475 odd original offsets are counted twice, accounting for the entire difference between 902,973 pairs and 902,023 inputs.
