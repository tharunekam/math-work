# The signed contribution of a moving marked Euler prime to a small interval

Let the prime bits be independent with P(B_p=1)=1/p, let e_p=1-1/p, and put R=product e_p^{B_p}, with distribution mu. Write H=log(1/h). Fix 30/43<l<u<1 and a Lipschitz function w:R->[0,1] supported on [l,u]. Give each selected p the color with independent chance w_p=w(log p/H). The probability of at least one color given the mask is W_h=1-product_{B_p=1}(1-w_p). All products involving w have finite support.

Fix x in (0,1), intervals I,J of positive fixed lengths and bounded endpoints, and any A>1. For a fixed larger bounded interval M around 0 containing I,J in its interior, set mu_h(I)=mu(x+hI). Define a submeasure nu_h(I)=E[W_h 1_{R in x+hI}]. Then

    |nu_h(I)/|I| - nu_h(J)/|J|| <= O(epsilon_h) mu_h(M) + O(h^A),             (1)

where epsilon_h << exp(-c H^(1/4)) for h sufficiently small, with constants allowed to depend on the fixed data. This uses Guth and Maynard, Corollary 1.3, New large value estimates for Dirichlet polynomials, Ann. of Math. 203 (2026), DOI 10.4007/annals.2026.203.2.6, arXiv:2405.20552. It is unconditional on x's differentiation behavior. Both estimates are uniform for x in a fixed compact subinterval of (0,1).

The left side admits a stronger total variation interpretation. Mark one distinguished prime by assigning independent colors with the stated chances and choosing the colored prime with smallest independent uniform priority, if one exists. Keep the entire mask left after deleting that prime. For the two interval-restricted joint sublaws of this retained mask, the total variation of their difference after length normalization satisfies the same bound (1). In particular one may test both sides against the same arbitrary measurable function of the retained mask bounded by one. The priority and its value can also be retained under the proof below.

## Unconditioned deletion and the constant on each fiber

Take fixed l0,u0 with 30/43<l0<l<u<u0<1 and let Omega contain the primes between h^(-l0) and h^(-u0). Freeze the entire mask outside Omega and denote its (almost surely positive) ratio by t. For a word m within Omega use its actual product probability P(m) and set s=t product_{p in m}e_p. With a distinguished p not in m, the word m union {p} has probability P(m)/(p-1). The chance p is distinguished given that word is

    w_p times integral from 0 to 1 of product_{r in m}(1-v w_r) dv.

This follows by conditioning on its priority v. Summing over the possible p gives exactly W_h on the original full mask. For fixed m and v the product is independent of p and is at most 1. The remaining fiber sum for I is

    T_I=sum_{p in Omega, p not in m, s e_p in x+hI} w_p/(p-1).

Let K=ceil(C_A H/log H), with C_A sufficiently large. The number of marks in Omega has bounded ordinary mean by Mertens' theorem. Its probability of exceeding K is at most (e mean/K)^K=O(h^A), with any desired larger power on increasing C_A. Since the selected-prime probabilities on a word sum to at most 1, dropping all words with more than K marks costs O(h^A) even jointly with the retained mask. Work thereafter with |m|<K.

Call a base active when its fiber has a possible real prime parameter y in [h^(-l),h^(-u)] satisfying s(1-1/y) in the convex hull of x+h(I union J union {0}). Otherwise both integrals vanish. For active bases s=x+O(1/y+h) and s-x=s/y+O(h)>0 since h y=o(1) uniformly. The inverse at x is P=s/(s-x)~y. For bounded z the exact inverse at x+hz is P/(1-hzP/s). Its distance from P is O(h P^2); all these inverses stay inside the enlarged band Omega for small h. For a fixed nondegenerate interval I the inverse interval has length

    |I| h P^2/s (1+O(hP)).

Consequently with a_s=h P/(s log P), uniformly over active bases,

    T_I=|I| w(log P/H) a_s + O(delta_h a_s),                                  (2)

and identically for J. Here delta_h << exp(-c H^(1/4)). To check (2), the inverse interval has length >>P^(17/30+sigma) with a fixed sigma>0 because 2-1/l>17/30. Corollary 1.3 gives prime count length/log P up to relative O(log P exp[-c(log P)^(1/4)]+hP), uniformly. When the interval exceeds the stated upper length P^0.99, split it into comparable pieces of order P^0.98, treating variation in their starting logs by O(hP). One can split whenever its length exceeds P^0.98; equal pieces between P^0.98/3 and P^0.98 are then admissible. Endpoint inclusions change the count by at most two. All candidate odds 1/(p-1) equal (1+O(hP+1/P))/P. Replacing w(log p/H) by w(log P/H) costs O(Lip(w) hP/H). Removing the at most K occupied sites from the unrestricted sum costs O(K/P), a relative O(K log P/(h P^2)) on the scale a_s. Because P is comparable to a number in the strict support range, these polynomial errors are absorbed in delta_h.

## Summing every base with its actual weight

For every active base the same prime count applied to M with unit weight shows

    a_s << sum_{p in Omega, p not in m, s e_p in x+hM} 1/(p-1).

Summed against P(m), the right side charges each child once per eligible marked p. Every retained child has at most K marks in Omega. Integrating over the exterior mask therefore bounds the total active a_s by O(K)mu_h(M). The common priority-product in (2) is at most 1, even if multiplied by an arbitrary bounded measurable test of the complete retained mask and priority v. Subtract the two normalized versions of (2) fiber by fiber, integrate their absolute errors and add the discarded probabilities. Since K exp(-c H^(1/4)) << exp(-c' H^(1/4)), this proves (1) in total variation. The proof also exhibits the leading common fiber measure explicitly through a_s, P(m) and the priority density. No conditional prime distribution is assumed.

## Consequences at a single point

At any x of finite upper symmetric density, nu_h(I)/(h|I|)-nu_h(J)/(h|J|) tends to 0. Along every sequence on which the marked symmetric mass divided by the window length converges, the marked tangent is the corresponding nonnegative multiple of Lebesgue measure, as follows first on rational intervals and then on continuous compactly supported tests. If w=1 on a compact exponent interval [l1,u1] strictly between l and u, every mask contributing to 1-W_h has no selected p in [h^(-l1),h^(-u1)]. Thus every signed interval discrepancy of order h at x must come from the complementary weighted sector, to an o(h) error. Variation of the absolute common scalar with h remains possible. This theorem by itself does not establish the existence or nonexistence of a finite positive first derivative.

There is also a sharp fixed-exponent conclusion. Fix a compact exponent interval within (30/43,1), a finite-upper-density x, and dyadic h=2^(-n). For Lebesgue-almost every pair a<b in that compact interval, the same o(h) signed estimate holds when W_h is the exact indicator of at least one mark in [h^(-a),h^(-b)]. To see this, fix kappa>0 smaller than 1 minus the upper endpoint of a slightly enlarged compact interval. Taper the indicator of [a,b] over exponent widths h^kappa at both endpoints. Its Lipschitz constant O(h^(-kappa)) still contributes a polynomially small error to (2). The difference between the sharp and tapered presence functions is bounded by the indicator of a mark within exponent distance h^kappa of either boundary. For a single varying endpoint z, integrate this boundary error restricted to x+hM, divided by h, in z. Below K marks its integral is at most 2K h^kappa mu_h(M)/h, uniformly bounded by O_x(K h^kappa). The discarded event contributes O(h^(A-1)); both bounds are summable over n. Tonelli shows the edge contribution divided by h tends to zero for almost every z along all these dyadic scales. Take the common full-measure endpoint set for a countable exhaustion of bounded M and rational I,J. The exceptional endpoint set may depend on x, and this sharp hard-cutoff statement is along dyadic h.
