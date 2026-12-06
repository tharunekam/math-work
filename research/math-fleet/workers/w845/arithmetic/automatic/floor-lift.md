# Closed first-row formula for all nine factors

Let G=∏_{k=1}^9(1−X^k)⁻¹=∑g_nXⁿ and H=∏_{k=2}^9(1−X^k). Write U_k(X)=∑u_k(j)X^j where u_k(j) is 0 or 1 and the chosen sign is ε_k(j)=1−2u_k(j). Assume all constant signs are +1. Fix a ternary signed target C whose constant is 1 and whose parity agrees with G. The first row lifting the eight given remaining rows to this target modulo four is given by

    u₁(n) ≡ [Xⁿ] H(G−C)/2 + ∑_{k=2}^9 u_k(⌊n/k⌋)  (mod 2).

The right side determines the unique sign in each degree. The eight contributions from the other rows are point samples; no signed partition convolution is needed to compute a first-row coefficient.

**Proof.** Expand the eight-factor signed product Q modulo four after replacing each signed factor by (1−X^k)⁻¹−2U_k(X^k). With P=(1−X)⁻¹ this gives PQ≡G−2∑_{k=2}^9 G(1−X^k)U_k(X^k). The modulo-four equation for (P−2U₁)Q is U₁≡H(PQ−C)/2 mod 2. Now HG=P, and P(1−X^k)=1+X+⋯+X^{k−1}. Its product with U_k(X^k) has coefficient u_k(⌊n/k⌋). In characteristic two the signs of the summands are immaterial. This also proves uniqueness.

**Fixed periodic data.** Put p_n=g_n mod 2 and write C_n=p_n(1−2t_n) with arbitrary bits on its zero positions. Then (g_n−C_n)/2≡bit₁(g_n)+p_nt_n mod 2, where bit₁ is the second binary digit. The constant C_0=1 forces t₀=0. Let S be the 24-element support of H mod 2 and B=H·∑bit₁(g_n)Xⁿ in characteristic two. The formula uses only B_n, the bits p_{n−s}t_{n−s} for s∈S (extended by zero below zero), and eight floor samples from the supplied rows.

The code computes q=∑_{n<20160}(g_n mod 4)Xⁿ, then verifies **every coefficient** of q∏_{k=1}^9(1−X^k)=1−X^20160 over ℤ/4ℤ, including the high end. Thus g_n mod 4 is periodic from its first term. The final 44 coefficients of q vanish; the short convolution defining B wraps without a left-edge correction. A verified comparison of the two half tables establishes period 10080 for p and B. Their numbers of ones in that period are 4860 and 5012.

**Automatic inputs.** A floor sample preserves automaticity in every base b. For a digit machine for u with rule u_q(bn+d)=u_{δ(q,d)}(n), start a new machine with k copies of its initial state. Interpret a state tuple q as the function n↦u_{q[n mod k]}(⌊n/k⌋). Its transition on d sends coordinate r to δ(q[(br+d) mod k],⌊(br+d)/k⌋), and its terminal value reads coordinate zero. Transition signs can be absorbed by duplicating states with sign ±. Ordinary shifts, Boolean sums and products give the first row from this construction. The formula works for arbitrary, including nonautomatic, inputs. For any automatic candidate, the exact integer invariant in digit-flatness.md can check global flatness. A compatible mod-four answer still permits an integer coefficient of magnitude greater than one.

The test reconstructs all 136 first-row signs of the degree-135 record, checks every coefficient through 280 for independent nonperiodic inputs, and exercises the eight floor machines against direct evaluation through 4095. Run `node floor-lift-tests.js seed135-signs.json` with `floor-lift.js` alongside it.
