# Safe-prefix likelihood envelopes for sequential distortion

Generation 53, W39. Restricted progression admissibility, not a full proof of A154404. Written elementary argument; not Lean-checked or independently analytically reviewed. Extends the guarded first-failure argument at 090b7ae38ea0201bc2f1489a245a14914458be2b (generation 52) and the sequential distortion method at e755a0434bdeccd6a12e96023d86c115bb4ba920 (generation 51), which credits the distortion method in covering-system literature (arXiv:2211.01417). No claim of novelty for the general probability machinery.

## Lemma

Let mu be a finite product of probability laws on d ordered coordinates. For each i, group the hard atoms with largest coordinate i into their union fiber B_i(x_<i) on coordinate i. Write f_i(x_<i) for its mu_i mass. Let Z_k mean no hard failure through k, with Z_0 the certain event. Fix 0<delta_i<1. Define a sequential law nu with normalized conditional density g_i relative to mu_i as in generation 51: for f_i<=1-delta_i put zero on the bad fiber and 1/(1-f_i) on the good fiber; otherwise put 1/delta_i on the good fiber and (f_i-1+delta_i)/(delta_i f_i) on the bad fiber. At f_i=1 the latter density is one. Its conditional bad probability is e_i=(f_i-1+delta_i)_+/delta_i. On a good outcome the density equals kappa_i=1/max(delta_i,1-f_i).

For any k, nonnegative h supported on S subset [k], choose a guard G on S implied by Z_k. For each j in S choose a nonnegative function K_j depending only on retained earlier coordinates (some D_j subset S intersect [j-1]), with g_j <= K_j on Z_k. For example bound kappa_j over all safe prefixes with the specified D_j values; a valid constant is delta_j^(-1). Then

    E_nu[1_{Z_k} h] <= E_mu[1_G h product_{j in S} K_j].

Proof: on Z_k replace each retained density by its envelope and replace 1_{Z_k} by 1_G. The pointwise upper integrand is nonnegative everywhere, including outside Z_k. Integrate the omitted coordinates in reverse order: retained factors, h and G depend only on S, so each omitted conditional density integrates to one after the later omitted densities have disappeared. Future coordinates beyond k also integrate to one. This establishes the inequality without any independence assumption under nu. Empty S is allowed.

Apply with k=i-1 and h=e_i, so that the first-failure probability at i is E_nu[1_{Z_{i-1}}e_i]. Bound this by b_i (cap at 1 if useful). For each charged r-fold intersection use k=d and its indicator h to obtain a bound U_I, and let C=sum U_I; the charged factorial-moment argument of generation 47 bounds the event of at least r charged hits on Z_d. Hence the probability of success under nu is at least 1-sum b_i-C. If the product of the good-fiber likelihoods on success is bounded by L>0, then

    mu(success) >= (1-sum b_i-C)/L

whenever the numerator is positive, since the joint nu density on success is at most L. Uniform envelopes and L=product delta_i^(-1) recover the earlier criterion. Local guards may be projections of necessary safe conditions. The lemma only supplies a sufficient criterion and does not assert that such bounds always certify success.

## Exact nonredundant 19-prime example

Take u=1 mod 12 and unit coordinates x_q=u mod q for q=7,5,13, with Fibonacci index s=6u and coordinate order 7,5,13. The explicit 19 distinct odd primes, exact Fibonacci periods and target residues are in verify-wheel.py, using the existing certified period inventory of generations 51 and 52 with a new nonredundant combination. Both implementations verify each actual Fibonacci residue predicate agrees with the listed atom, by recurrence versus fast doubling and independently enumerated assignments. The period divides 6*5460, so the checks exhaust the allowed indices. There are 288 assignments. For the first coordinate, values 1..4 are forbidden. At the second, values 3,4 are always forbidden, and 2 is additionally forbidden at x7=5. At the third, values 1..5 are always forbidden, and 6..12 additionally forbidden at x5=1. Exactly x7=6, x5=2, x13 in 6..12 survive. Each of the 19 atoms has an exclusive hit (see wheel.log), proving none is redundant in this family.

Use delta7=1/3, delta5=1/4, delta13=7/12. No earlier failure. The only first-failure fiber at stage 13 is x5=1 (e13=1 there, zero elsewhere). The guard on both earlier coordinates requires x7 in {5,6}. K7=3, and K5 is 4 at x7=5 and 2 at x7=6 (actual safe likelihoods; take any nonnegative values outside the guard). The new first-failure upper bound is (1/24)*3*(4+2)=3/4. On success, L=3*2*12/7=72/7. The resulting original probability lower bound is (1/4)/(72/7)=7/288, exactly the observed probability.

Strict comparison only under the specified fixed order and requirement of zero earlier leakage: any such generation-52 uniform cap must have delta7<=1/3 and delta5<=1/4. If retaining only x5, its projected guard must allow 1, giving the old product-cap bound at least (1/4)/delta5>=1. If retaining both earlier coordinates, the guard must allow (5,1) and (6,1), so the bound is at least (2/24)/(delta5 delta7)>=1. The new envelope certifies positivity in this regime without relaxing the earlier constraints. We do not assert failure of all other choices of deltas (including those allowing earlier leakage), reorderings, regroupings, or unrelated methods.

## Progression consequence

Use the exact CRT R,M from wheel.log with R odd and R equal to the listed residue modulo each prime. The verified allowed u=97 has s=582 and F_s not congruent to R at any listed odd prime. Choose positive t by CRT, t=2 mod 4 and t=(p+1)/2 mod p for each listed odd prime p. Kummer's carry formula gives p divides C_t: the units carry in t+t occurs and p does not divide t+1; also v2(C_t)=s2(t+1)-1>=1. F_s is even. Thus gcd(R-F_s-C_t,M)=1. Dirichlet's theorem yields infinitely many odd primes in this residue class and hence infinitely many represented members in R mod M, with fixed registered indices s>=2, t>=1. This is not positivity at every member of that progression, much less at every integer n>4.

Replay: python3 verify-wheel.py (standard library only). The primary and audit independently reconstruct the exact predicates and agree on every one of 5472 predicate entries; the fraction calculation and exclusive-hit checks are exact. This is a computational check of the example, not a kernel proof or independent analytical review of the lemma.
