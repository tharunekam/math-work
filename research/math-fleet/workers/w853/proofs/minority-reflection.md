# Averaging the minority singleton and the inner adjacent-band cofactor test

Fix a reflecting plane and a nonnegative radial weight w that is nondecreasing as a function of distance. With endpoint radii a,b>0 and signs s,t, write
$$
 w(|sa-tb|)=U-stV,\qquad
 U=\tfrac12(w(a+b)+w(|a-b|)),\quad
 V=\tfrac12(w(a+b)-w(|a-b|)).
$$
Then U≥V≥0. A point on the reflecting plane may be assigned either sign since V=0 on every incident edge. Use the labelled-slot matching argument of 933c8c18c280c24b4666ade38e6b6c2ceeb6da18. Paired sites exchange their signs independently, so a path between singleton endpoints contributes the product of its U's minus the product of its V's times the endpoint sign product, while a cycle gives a sum of the two products.

Allow any number of singleton endpoints to have independent random orientations at their fixed radii, in addition to the signs of fully paired sites. When each of these free orientations is fair, a path with one such endpoint and a fixed end has just its U product after averaging. The same holds with two independent fair endpoints. The orientation of other paths is independent, and the factors are nonnegative. If all remaining fixed endpoints except one lie in the same half-line, moving the distinguished endpoint to the opposite half-line cannot decrease the averaged permanent: its path either reaches a fair endpoint (no effect) or a fixed endpoint (favorable). The same argument works if each random sign is biased towards the common half-line, since an averaged endpoint sign then has the same sign as that half-line. This is a statement about independently averaged orientations; a single fixed minority can have an unfavorable effect.

For instance, let C_ij be cofactors on the full interval 0,…,n−1. For a reflection about j+1/2 at or to the right of the midpoint, if i and i'=2j+1−i are a pair inside the grid, then
$$
 C_{i,j}+C_{i',j}\ \ge\ C_{i,j+1}+C_{i',j+1}.
$$
Indeed removing either row corresponds to one fair singleton orientation, and removing column j leaves the distinguished singleton on the right, opposite the left overhang. If the deleted row is in the overhang, the basic one-singleton comparison applies directly. Therefore S_j=Σ_i C_ij decreases weakly as j moves from the middle to the right boundary and reverses on the left. More generally, for symmetric row weights increasing with distance from the middle, the weighted column sums have this same ordering: in every row-pair the deletion on the right has at least the weight of the deletion on the left, so the surviving row singleton is biased left. All these statements apply to the natural kernel and to the first half of the inner 1↔2 interpolation, up to and including the equality of its two short weights.

There is a precise limitation to conditioning on the orientation of a fixed minority. Consider a distinguished row singleton and distinguished column singleton, with the other singleton endpoints on the same side. For a fixed slot matching, take the mixed difference of its averaged weight, corresponding to the two distinguished endpoint signs ++, -- with positive coefficients and +-, -+ with negative coefficients. If the two endpoints lie on the same path the factor is minus four times its V product. If they are on two distinct paths, the mixed factor is plus four times the product of the two V products. Untouched components have nonnegative factors. Thus neither individual type has the sign desired in all situations.

**A sufficient pointwise inequality tested exactly throughout the interpolation.** Set D=|i−j| and A equal to D with only distances 1 and 2 exchanged, and let C_ij(t) refer to (1−t)D+tA. For every 4≤n≤17 and every 0≤t≤1,
$$
 2 C_{i,i+2}(t)\le C_{i,i+1}(t)+C_{i+1,i+2}(t)
 \qquad(0\le i\le n-3).
$$
The check verifies every individual coefficient of this difference at D+zA for z≥0; evaluating t/(1−t) and taking the leading term at t=1 gives the claim. Every coefficient is positive except two zeros at n=4. Summing shows that the derivative of the permanent, 2(F₁−F₂), is at least C₀₁+C_{n−2,n−1}>0. Thus the actual permanent is strictly increasing throughout this interpolation at every one of those orders. At n=3 the displayed sufficient local inequality fails near t=1; direct analysis gives the endpoint result separately.

The exact standalone source b0f8a83c670d6d361f2cfecf9c362af44be817fb uses forward and suffix subset tables to compute the adjacent and next-adjacent cofactors in one pass. Large-base digits encode the ordinary nonnegative polynomial coefficients of each cofactor separately, before taking any difference. Run node cofactor-windows.js n. The entire finite receipt is da710278b27b6c1fb1329e3435441a0805eaf00d.

Freezing each exterior-to-exterior partial matching separately cannot prove the local inequality. For example take n=7,t=0 and the triple at positions 2,3,4. Leave exterior rows 0,1 and exterior columns 5,6 dangling (the other exterior rows and columns can be fully matched). The symmetrized local residual C_ab+C_ba+C_bc+C_cb−2(C_ac+C_ca) equals −196. These computations give evidence for the local inequality at n≥4; they do not establish it for all dimensions.
