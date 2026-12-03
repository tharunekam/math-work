# Independent review of two uniform H2 component arguments

Reviewed 2026-12-03 09:17 UTC. Scope: mathematical arguments and exact arithmetic;
not a Lean/OMA root verdict. The remaining q0 middle-density mixture is open.

## q=1 components

The local avoidance probability for C=1+2 Ber(u/g) is bounded by
(1-w)(1-t(2w-w^2)). Both logarithmic bounds in TOP_Q1.md have the correct
direction. Minimizing the quadratic in t gives the bracket lower bound1/3;
the displayed factorization in w proves it on [0,1]. The resulting sufficient
threshold is d>=3L^2/(2g(g-1)); since L<=3g, d>=27 is sufficient for every g>=2.
For smaller d and g>=42, the cubic inclusion-exclusion bound and
8ug<=(g+2u)^2 give the stated strict comparison. The remaining21,359 integer
checks were reproduced with matching receipt. The singleton layer identity
and Bernoulli bound hold also at the endpoint k=g, with zero coefficients
beyond its population size. Independence justifies convolution.

Conditioning on the lower memberships preserves independence and uniformity
of both top subsets. Therefore the local comparison multiplies a nonnegative
exterior polynomial. Repeated top-block averaging preserves order, the total
sum, and nonnegative linear gap substitutions. This proves the full ordered
coefficient inequality for each q=1 component, as claimed.

## Dense doubled subsets

The sign bracket in D(u) is increasing on its feasible support. The conditional
exterior factor is coefficientwise increasing by removing one selected lower
input and replacing its square by the predecessor square. Single crossing and
nonnegative total signed mass therefore imply the desired comparison.
The tilt ratio choose(2u,d)/choose(2u,2) is increasing, including its initial
zeros. The hypergeometric moment calculation for the tilted reciprocal is
correct. The triangular-weight identity for g^2 f_d/choose(d,2) follows by
summing second differences, and its monotonicity follows from the minimum of
two sampled indices. Evaluating at d=2g and using (1-1/g)^(2g)>=1/16 gives the
claimed16/17 sufficient density. Singleton-subset multiplication and repeated
top averaging preserve the coefficient order.

No defect was found in either proof. These lemmas settle stated components;
they do not yet establish the full rounded H2 mixture or original conjecture.
