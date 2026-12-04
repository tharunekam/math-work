# Checks of rough-factor descent rules

For a coordinate $x\ne0$ and $p=3,5$ let $\rho_p(x)$ be the number of prime factors with multiplicity left after removing every factor 2 and $p$ from $|x|$. Give a zero coordinate infinite cost. Score a shell point $Q$ by minimizing $\rho_3(Q_i)+\rho_5(Q_j)$ over $i\ne j$. Zero score gives a valid representation. A move at a prime $\ell$ sends $Q$ to any integral vector $\alpha Q\beta/\ell$ with $\alpha,\beta$ Hurwitz integers of norm $\ell$. All signed permutations are allowed before and after the move.

The generated paths in adaptive-rotations.txt exhibit three inputs where a path with three intermediate vertices of score one reaches score zero, but no single move at $2,3,5,7$ lowers the initial score. The pure-Python implementation generates the quaternion matrices and explicitly closes their input actions under all signed permutations.

For a case with adaptive labels, start from
$$
 Q=(11^4,3^{12},7\cdot5^8,2\cdot13^9),\quad \|Q\|^2=449821635567280108503.
$$
Allow every prime dividing any current coordinate and also $2,3,5$. From $Q$ the six possible labels are $2,3,5,7,11,13$. The 55 distinct integral images up to absolute coordinate permutation include just one point of score at most one, $Q$ itself. The independent C++ checker directly enumerates all quaternion factor pairs after all 384 signed input permutations, checks every output norm, and reproduces the score histogram. It also verifies a separate exact score-zero representation $(1,1,11335659945,17925525074)$. Hence even moves accepting equality in this primary score cannot leave that source under the indicated adaptive rule. Arbitrary auxiliary primes and transient increases remain possible.

Two smaller hand checks clarify the scope. At $439=1^2+11^2+11^2+14^2$, stripping 11 to 1 while keeping it the second restricted coordinate cannot work even after full resynthesis of the other three coordinates. Every eligible first square among $1,9,81,4,36,324$ leaves a binary remainder with a prime $3\bmod4$ of odd valuation. Replacing 11 by 2 likewise fails, with remainders 434, 426, 354. An actual success is $439=3^2+5^2+9^2+18^2$. At $543=1^2+11^2+15^2+14^2$ all six pair norms are in $\{122,226,197,346,317,421\}$. Each is a prime $1\bmod4$ or twice such a prime, so it has a unique unordered nonnegative two-square decomposition. Replacing any pair by any other pair of the same norm leaves this multiset fixed, although $543=1^2+1^2+10^2+21^2$.
