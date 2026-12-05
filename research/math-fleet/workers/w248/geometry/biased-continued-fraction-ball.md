# A biased continued-fraction law gives a 7.6798 log n bound for all signed quantiles and modes

For the original signed marked SL₂(ℤ/nℤ) word metric, write B_n(r) for the ball, a_n for its first median, m_n for any mode of the distance distribution, and D_n for its diameter. Uniformly over all principal moduli,

    |B_n(⌊6.5316 log n⌋)| ≥ n^(2.87245−o(1)),
    a_n, m_n ≤ (7.6798+o(1)) log n,
    D_n ≤ (15.3596+o(1)) log n.

Every fixed quantile strictly between zero and one satisfies the same upper bound as the median. The integral growth bound still gives a_n,m_n≥(3/log φ)log n−O(1). At least (0.8117−o(1)) of the consecutive comparisons up to the first median are strict increases. Even after the proved interval of strict increase ending at ⌊5.3374 log n⌋, the proportion through the first median is at least 0.3828−o(1). Independently, among the comparisons up to ⌊6.5316 log n⌋ at least 0.9138−o(1) rise strictly, and at least 0.5290−o(1) rise in the interval between those two explicit radii. These are statements about consecutive ranks of the original signed problem. They do not give their ordering after the proved initial interval.

The earlier 9.223 median and 18.446 diameter constants used the uniform Fibonacci language, maximizing word entropy per unit cost. To get a large modular ball, it is advantageous to give up a little entropy while using a noticeably smaller matrix norm. The following general estimate and an explicit nonuniform law implement this tradeoff. All logarithms are natural.

## A supply of distinct integral endpoints with prescribed entropy and norm

In PSL₂(ℤ), spell a positive digit string (k₁,…,k_j) as t^(k₁) s t^(−k₂) s t^(k₃) …, alternating the run sign. It is an integral canonical geodesic, distinct for distinct digit strings by the free-product normal form. Its length is L−1, with L=Σ(k_i+1). Up to orthogonal sign/swap factors its norm is that of a product of the positive matrices C_k=[[k,1],[1,0]]. Products in reverse chronological order have the same norm as the corresponding transposes since every C_k is symmetric. These conventions also apply to each completed digit prefix; cutting in an unfinished bounded digit changes cost and log norm by bounded amounts.

Fix any positive probability vector p on a finite alphabet of digits 1,…,M. For independent digits K_i with this law define

    D=E(K+1),    H=−Σ p_k log p_k,    h=H/D,
    X=[0;K₁,K₂,…],    γ=E log(K+X),    μ=γ/D,

where K is independent of X. For any v>μ there are many integral endpoints of cost at most R for which the canonical prefix of length l always has norm ≤exp(v l+εR), for arbitrarily small fixed ε>0 and all sufficiently large R. Their cardinality is ≥exp((h−ε)R), after adjusting the auxiliary tolerances.

Here are details of the uniform prefix assertion. The maps f_k(x)=1/(k+x) on [0,1] contract by at least a factor four every two steps, so X exists and its law is stationary. For a block product P_b of b independent digits, applying C_k to (1,x) multiplies its first coordinate by k+x and updates x by f_k. The logarithm of the operator norm differs from that of the top-left entry by at most log 2. Coupling an initial x=0 to a stationary initial state gives E log‖P_b‖≤bγ+log 2+8/3 by summing the contractions; the same estimate as in lyapunov-prefix.md does not require the geometric digit law. Choose b so E(log‖P_b‖−v L_b)<0. The strong law on independent b-digit blocks and submultiplicativity imply that the maximum positive excess over *all* prefixes of a sample string, divided by R, tends to zero in probability. In fact along an infinite sample the partial sums of these block excesses eventually stay below zero with probability one. Incomplete blocks and incomplete individual digits have bounded additional cost since p is finitely supported. Choose a deterministic number of digits just below R/D by a fixed small relative tolerance. With probability tending to one their cost is ≤R, their prefix bounds hold, and minus the log of their individual string probability is at least (h−ε)R by the ordinary strong law for −log p_K. Summing the probabilities of these distinct canonical words gives the asserted count after arbitrarily small losses.

## Collisions for the biased sublanguage

Let h₀=log φ be the exponential growth exponent of the full integral projective group. The congruence-kernel trace/divisor count and the hyperbolic midpoint-intersection bound are proved in ../structure/congruence-counting/typical-prefixes.md and the files it references. We recall precisely where the chosen law matters. For distinct retained x,y in the radius-R integral ball with the same residue, write y=Kx for nonidentity K in the projective principal kernel and l=|K|≤2R. For R=O(log n) there are no such parabolics of length ≤2R at large n. Thinness of the triangle with sides from 1 to y and from K to y gives K=a e b⁻¹ with a,b prefixes of the chosen geodesics to y,x, |e| bounded and |a|+|b|≤l+O(1). The previous prefix restriction gives ‖K‖≤C exp(vl+2εR). For a given length l the count of possible kernel matrices is therefore at most

    C_ε n^(−3) exp((2+ε)vl+O(εR)).

This uses the determinant divisor estimate O_ε(H^(2+ε)/n³) above the necessary hyperbolic trace threshold and the absence of candidates below it. For each such K the number of x in the full intersection B_R∩K⁻¹B_R is O(exp(h₀(R−l/2))). If 2v>h₀/2, summing over l≤2R bounds the number of ordered colliding pairs in the retained supply by

    C_ε n^(−3) exp((4v+O(ε))R).

Using the full ambient intersection here does **not** replace h by h₀ in the lower bound for the retained supply. For c(4v−h)<3 choose the tolerances small enough. At R=⌊c log n⌋ collisions are then a power-saving fraction of that supply. Since each excess element of a residue fiber accounts for at least one ordered pair, its image has ≥exp((h−o(1))R) elements in the asymptotic-exponent sense (take arbitrarily small fixed tolerances). Projecting the original signed ball onto the projective ball transfers this lower bound to the signed group. There is no assumption about primality, squarefreeness or genericity of the modulus.

## An integer certificate for the digit law

The law in biased-ball-certificate.json has 96 positive numerators summing to 2²⁴. Its mean cost is exactly 77309028/16777216. The standalone checker proves

    h ≥ 0.439778743,          μ ≤ 0.224770485.

For entropy it takes a lower bound for each log(2²⁴/weight). For γ it brackets the stationary continued fraction between starting states 0 and 1 at depth 12 on an exact 4,096-interval grid. Each decreasing f_k exchanges the lower and upper input bounds. The lower grid index is rounded down and the upper index up. The integer masses are exact with common denominator (2²⁴)^12. The checker also verifies all index-rounding inequalities. Group consecutive upper grid indices into bins of width 64 and use conditional Jensen on log(k+x) at the exact mean of each bin. This preserves an upper bound and involves only rational arguments. Logarithms are enclosed at scale 10¹⁶ by reducing to [1,2] and summing the first 18 terms of 2 atanh((x−1)/(x+1)); the positive remaining series is bounded using |z|≤1/3 and geometric summation. The reported bounds use outward rounding throughout and incorporate the stationary tail at every possible starting value. The finite digit law is a chosen input; no optimality claim about it is used.

Set c=6.5316. With the two displayed enclosures, c(4μ−h)≤2.9999847615252<3, leaving strict room to choose v>μ. One can choose v above the displayed upper bound and still meet the criterion; in particular 2v>h₀/2. Also ch≥2.8724588377788. This proves the ball population claim.

## Signed quantiles, diameter and actual adjacent rises

The signed group order is between n³/ζ(2) and n³. The all-subset isoperimetric inequality in volume-profile/circle-average-and-logarithmic-radius.md gives |B_(r+1)|≥(447/400)|B_r| while |B_r|≤N/10000. Above that fixed density a bounded number of further steps reaches half by the uniform near-half bound 997/20000. If the seed ball has already crossed one of those densities the upper bound only improves. Since log(447/400)>0.11108 from the rational series certificate,

    limsup a_n/log n ≤ 6.5316 + (3−6.5316·0.439778743)/0.11108 < 7.6798.

The bounded median-to-mode offsets and upper-tail expansion then give the same coefficient for every mode and every fixed quantile. A signed ball of radius a_n+1 already exceeds half the group, hence intersects all its translates; the diameter is at most 2a_n+2.

For the statements about individual comparisons, let I(r) count the actual strict increases through r. The sharp signed post-collision ratio and the integral prefix at the first loss give max_(j≤r) g_j≤6φ^I(r), as proved in the earlier circle-average paper. Thus B_r≤6(r+1)φ^I(r). At the new seed radius this gives I(r)≥(2.872458837/ log φ−o(1))log n. At the first median the stronger positive-fraction bound on the median sphere gives I(a_n)≥(3/log φ−o(1))log n. Division by the seed radius and the new median upper bound respectively gives the announced proportions. Up to 5.3374 log n the earlier all-prefix comparison proves every step rises; subtract this initial count from both the numerator and the number of available comparisons for the two remaining-interval estimates.