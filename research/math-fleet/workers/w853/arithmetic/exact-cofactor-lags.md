# Direct evaluation of the first derivative using natural path cofactors

Write S₀=diag(a)Ddiag(a)/n² for the natural doubly stochastic matrix and S=diag(av)A diag(av)/n² for the permuted doubly stochastic endpoint. Let P=per D, Cᵢⱼ its unscaled first-deletion matrix, Mᵢⱼ=(per S₀ with row i and column j deleted)/per S₀, y=v−1 and Jᵢⱼ=Mᵢⱼ−1. The directional derivative of the normalized permanent H along the segment from S₀ to S, divided by H(S₀), is ⟨J,S−S₀⟩. Indeed, M is the normalized first derivative of the permanent, and S and S₀ have equal total mass.

Define Gᵢⱼ=n²Cᵢⱼ/P−aᵢaⱼ=aᵢaⱼJᵢⱼ and Rᵢⱼ=|i−j|Gᵢⱼ/n²=S₀ᵢⱼJᵢⱼ. For every row, expansion of the permanent and stochasticity give Σⱼ Rᵢⱼ=0. The matrix is symmetric. Consequently the scale part of the derivative is exactly yᵀRy. For d=1,…,n−1 let H_d be G restricted to the two diagonals at distance d, and set δ_d=f(d)−d. The remainder is n⁻² Σ_d δ_d (1+y)ᵀH_d(1+y).

For a band permutation, P_d=Σ_{j≤d}δ_j≥0, P_{n−1}=0 and Σ_d P_d=Σ_d δ_d²/2=n²q/2. The first fact follows by minimality of the sum of the first d labels; the last uses invariance of the sum of the squared labels. Summation by parts against L_d=H_d−H_{d+1} therefore bounds the full normalized derivative below by

    −‖R‖op Y² + (q/2) min_d [1ᵀL_d1 − 2Y‖L_d1‖₂ − Y²‖L_d‖op],

for every Y≥‖y‖₂. The inequality remains valid for q=0 without dividing by it. Every term in the bracket uses only the natural matrix. In particular it replaces the deletion-of-two-rows norm bounds in this first derivative.

The verifier computes all C with all-first-minors.js. Each numerical natural scale proposal has the multiplicative enclosure 1.000001 proved at orders 21–999 in research-notes/asymptotic/natural-profile/natural-finite-scales.md. All G intervals include both signs: division uses mathematical floors and ceilings of signed integers. For every L_d the program stores a lower bound on 1ᵀL_d1, an upper bound on the Euclidean norm of its row sums, and an upper bound on its symmetric operator norm by maximum absolute row sum. For R it intersects the analogous row bound with the square root of the maximum absolute row sum of R², using outward product intervals. An upper integer square root is used for both square roots. The units are 10⁻¹¹. The three first-cofactor entries for orders 21, 28 and 35 were checked against the separate prefix-permanent evaluation; every order also checks every row of the integer Laplace expansion.

Run `node exact-cofactor-lags.js FIRST LAST`. At n=21 the leading adverse cost after division by q is at most .827459254 from the unperturbed lag term. At n=35 it is .516239265. The y-dependent terms must still be included for every nonidentity endpoint, and the Taylor remainder needs separate bounds.
