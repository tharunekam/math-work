# Rational centres and the number of Euler factors

For sorted integers p₁,…,pᵣ≥2, let Rⱼ be the product of the first j factors (1−1/pᵢ). Fix x=a/b with integers 0<a<b. If no prefix equals x, then

    |Rᵣ−x| ≥ x/((a+1)^(2^r)−1).

This follows from Pace Nielsen's 2015 first-crossing theorem. It is sharp in the integer-base model for every positive numerator a and every rank. Choose b=a+1 and pᵢ=(a+1)^(2^(i−1))+1. Multiplying the geometric factorizations gives Rᵣ=x/(1−(a+1)^(−2^r)). These factors need not be prime. [Nielsen, *Odd perfect numbers, Diophantine equations, and upper bounds*, Lemmas 1.2 and 1.4](https://doi.org/10.1090/S0025-5718-2015-02941-X)

## Derivation from Nielsen

Write Dⱼ=∏_{i≤j}pᵢ and T=(a+1)^(2^r). Distinct fractions Rⱼ and x are separated by at least 1/(bDⱼ). If a prefix first crosses below x, Nielsen's Lemma 1.4 bounds aDⱼ by (a+1)^(2^j)−(a+1)^(2^(j−1))≤T−1. All subsequent products decrease, so the claimed bound holds.

If Rᵣ>x, argue by induction on r. At r=0 the gap is 1−x≥1/b, as required. Suppose δ=Rᵣ−x<x/(T−1). Then Rᵣ(1−1/T)<x. If pᵣ≤T, appending T gives a sorted first crossing. Nielsen at r+1 gives a DᵣT≤T²−T, so δ≥1/(bDᵣ)≥x/(T−1), a contradiction. If pᵣ>T, deleting the last factor gives
Rᵣ₋₁−x=δ+Rᵣ/(pᵣ−1)≤δ+Rᵣ/T<2x/(T−1). Induction gives at least x/(√T−1)=(√T+1)x/(T−1), also a contradiction.

For squarefree m with r prime divisors and a nonattained rational x, a necessary condition for |φ(m)/m−x|≤h is (a+1)^(2^r)≥1+x/h. At x=1/2 the same assertion holds on odd supports. Equality there for integer bases occurs at the Fermat sequence. Its first five terms are prime. From rank six onward the integer extremal family includes the composite sixth Fermat number. This component does not bound the total weight of all qualifying patterns as h tends to zero.
