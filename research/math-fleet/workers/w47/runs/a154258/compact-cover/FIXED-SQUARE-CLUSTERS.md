# Distinct prime residuals clustered at a fixed squared Fibonacci term

Fix M > 0 and an input class r modulo M. Suppose there is a valid pair (s,t), s,t ≥ 2, with at least one of F_s,F_t odd, such that r−F_s−F_t² is a unit modulo M. For each fixed m ≥ 1 there is a **single finite list** of indices J, a constant H, and an exponent k depending on m, such that many inputs n ≡ r (mod M) have at least m distinct prime residuals n−F_j−F_t², j in J. All these primes lie in [n−H,n]. Both J and H stay fixed as n grows.

In particular the number of distinct prime residuals in this progression is unbounded even with the squared index fixed. In the opposite case, where no admissible pair has a unit residual modulo M, every prime in every representation of an input in the class divides M. Its number of distinct prime residuals is uniformly bounded by the number of distinct prime divisors of M. These alternatives also separate the classes containing any input with more than that many distinct prime residuals.

## Constructing an admissible tuple

Apply the fixed-multiplicity theorem below with k linear forms. Put D = 2M·k!, and take a period T of the Fibonacci state modulo D. Use indices j_i = s+iT for 0 ≤ i < k and shifts x_i = F_(j_i)+F_t². They are strictly increasing since s ≥ 2. All x_i agree modulo D and each retains the required oddness. Choose a prime q>D congruent to r−x_0 modulo M by Dirichlet. For every prime p dividing D the same n_0=q+x_0 satisfies n_0≡r modulo M and is distinct from all x_i modulo p. For a prime p not dividing D, we have p>k and p does not divide M. Choose a residue outside the at most k residues of the x_i modulo p, and combine it with r modulo M by CRT.

Choose a fixed C≡r modulo M larger than all shifts. The forms L_i(h)=Mh+C−x_i are admissible in the usual sense. Indeed the preceding local tests give an integer h outside every forbidden residue for that prime, since n runs through C+Mh. The forms are distinct, primitive, and have positive coefficients.

## Quantitative conclusion

For each fixed ε with 0<ε<5/12, Maynard's Theorem 3.4 gives a k depending on m (bounded by exp(O(m))) and ≫ y/(log x)^k values of h in [x,x+y] for which at least m forms are prime, uniformly when x^(7/12+ε)≤y≤x and x is sufficiently large for the fixed data. Thus n ranges over [Mx+C,M(x+y)+C]. Every one of these primes gives an original witness with the preassigned squared index, and distinct forms give distinct primes. For dyadic intervals one can also demand that the selected primes are consecutive in the sequence of all primes, using the consecutive-primes clause of Theorem 3.1 with fixed forms and ordinary Bombieri–Vinogradov distribution.

Reference: James Maynard, *Dense clusters of primes in subsets*, Compositio Mathematica 152 (2016), Theorems 3.1 and 3.4. https://doi.org/10.1112/S0010437X16007296

The analytic prime-clustering theorem is used as a published mathematical input, separately from the Lean file proving the tuple-construction step. The result guarantees rich inputs inside each supported class. Pointwise coverage of all n>300 remains open.
