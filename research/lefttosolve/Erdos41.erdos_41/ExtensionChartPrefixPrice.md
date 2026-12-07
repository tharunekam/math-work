# Sharp all-prefix price of a moment curve over a square finite field

Let h≥2, p>h be prime, q=p^(2d), and t=p^d. Identify the coordinates of F_q^h with 2hd prime-field digits by any invertible F_p-linear transformation and any order. For each curve point (x,x²,…,x^h), lift each scalar digit to an integer in a fixed coordinate interval of width W, and pack the digits as Σ z_j B^j, least significant first. The digit representatives can depend on the whole point. Require B>hW. One physical site represents each retained parameter. For an increasing row a₁,…,a_n write its all-prefix price as max_i (a_i−a₁)/i^h.

For fixed h and fixed α>0, every such row with n≥αq has price at least

    c_h B^((2h−1)d) / t^h

for sufficiently large q (the threshold may depend on α). The bound is independent of the digit basis, order, individual repairs, and translations of either the integer row or the field curve. Moreover, for the canonical digits W=p−1 and every h(p−1)<B≤p^h there is a full q-site integer B_h row of **at most twice** that price scale. Thus the optimum has been determined up to constants depending only on h throughout all even extension degrees, including unbounded degree at fixed characteristic. For h=3 and q=p² with B comparable to p the optimal price is of order q; a cubic *endpoint* alone costs only a constant in this example.

## An interval estimate at each digit cut

More generally take q=p^k for any k, and put D=hk. Fix the top r integer digits. Their residue equations are r independent F_p-linear constraints on the h field coordinates. Every nontrivial additive character of this quotient gives, on the curve, the phase
$$
  \exp(2\pi i\,\mathrm{Tr}(c_1x+\cdots+c_hx^h)/p)
$$
with the c_j not all zero, by nondegeneracy of the trace pairing. Its complete sum has absolute value at most (h−1)√q by the additive Weil bound, since the highest nonzero degree is less than p. Fourier inversion on the r-dimensional quotient gives at most

    S_r=q/p^r+(h−1)√q

parameters in **each** prescribed residue fiber, even after arbitrary thinning. An interval of physical length H=B^(D−r) can meet at most two top integer digit vectors. Indeed the low parts have total variation at most W(H−1)/(B−1)<H. After subtracting their common minimum they all lie in [0,H). At most two consecutive high integers fit, and the allowed high coefficient intervals have width less than B, so a high integer has at most one admissible coefficient vector (reduce the difference modulo B and repeat).

For k=2d take r=d. There are at most 2ht sites in any interval of length H=B^((2h−1)d). This is less than αq for q large. The first site strictly above a₁+H has rank at most 2ht+1. Its price gives the lower bound, even if all representatives happened to fit in a much bigger interval than necessary.

## The matching integer construction

Write F_q=F_t⊕ω F_t, and use any prime-field basis on F_t. Each field coordinate x^j has a real limb and an ω limb, each consisting of d digits in [0,p−1]. Put **all h ω limbs above all h real limbs**. Within the upper half put the ω coefficient v of x itself at the top. Within the lower half put the real coefficient u of x at the top. Include all q parameters. Our words recover all field moments from an equality of integer h-sums, since the sum of h digits is less than B. Newton's identities in characteristic p>h recover the multiset of parameters. Thus this is an ordinary integer B_h row with repeats allowed.

Order the t limb values lexicographically by their digits. For zero-based index j, their packed B-value E(j) is the base-p digit expansion of j read in base B. For B≤p^h, E(j)≤j^h. Indeed appending a least significant digit u changes the two values to B E(j)+u and pj+u. Now B E(j)+u≤(pj)^h+u^h≤(pj+u)^h. The order of limb values is the same in the two bases.

At v=0 all ω limbs vanish. These t parameters occur first, and at rank j+1 the height is less than B^((h−1)d)(E(j)+1). Their price is at most twice B^((h−1)d). For v of positive index j there are already jt sites in preceding v blocks. The height in the current block is less than H(E(j)+1)≤2Hj^h, hence its price is at most 2H/t^h. Since B^d≥t, the latter upper bound also covers the initial subfield. The lower test at the first point beyond the subfield explains the price loss at intermediate ranks.

## Old sites with several integer lifts of the same field value

There is a useful consequence for h=3 in an arbitrary extension degree k, including fixed p≥5 and k→∞. Suppose a fresh single-representative chart contributes αq sites and an old integer B₃ row uses the same guarded digit geometry, up to translations, with the following field image: either it lies on an affine F_q-line, or it lies on an affine invertible prime-linear image of a moment curve. It may use multiple physical representatives per field point. Assume the union is B₃. Set r=ceil(k/2), l=3k−r, H=B^l and G=floor(3W/p)+1.

In a fixed high cylinder and for one fixed field point, each coordinate of a triple of old sites has a prescribed residue sum mod p and at most G possible actual sums. The top r coordinates are fixed integers. Thus there are at most G^l different physical triple sums from a single field-point fiber. Sidon order three bounds the population of that fiber by 6^(1/3)G^(l/3). In the curve case there are at most S_r field points in a cylinder. In the line case the three-field-point sum lies on a single affine line with q possibilities, so ALL old sites in the cylinder are bounded together by (6q G^l)^(1/3). Two cylinders per interval suffice. The fresh part supplies at most 2S_r sites there. In particular the union has at most O(√q G^(l/3)) sites in an interval of length H. The fresh chart alone cannot fit in that interval for large q, so the all-prefix cubic price is at least

    c (B/G)^l / q^(3/2).

For W≥p−1 and B>3W one has B/G≥3p/4. For any fixed p≥5 the last lower bound tends to infinity exponentially in k: up to a factor depending on p it is at least [p(3/4)^(5/2)]^k. This treats changes of earlier field, signed shifts, and multiple scalar representatives once the stated line-or-curve condition on the old residue image is known. A modular separation proof forcing that condition is a separate input. The result does not exclude an unrestricted integer graft whose field images fail it.

[ExtensionChartDigits.lean](ExtensionChartDigits.lean) verifies the arbitrary-order change-of-radix power inequality and the two-neighboring-high-values implication. [Native receipt](receipts/ExtensionChartDigits.verified.json). The [finite audit](checks/check_extension_chart_digits.py) constructs quadratic extensions over both a prime and a quadratic base field, samples arbitrary digit flags and noncanonical lifts, checks all-prefix prices, and counts true integer h-sums with repetitions (on a specified sample in the larger charts). [Results](receipts/extension-chart-digit-checks.json). The field estimate uses the classical [additive Weil bound, equation (1)](https://www.math.uci.edu/~dwan/IndexChar.pdf). The sharp chart theorem is a written deduction, and the unrestricted Erdős 41 statement remains open.
