# Independent root review of the finite squarefree-average obstruction

**PASS, ordinary mathematics.** The reviewed source is `FINITE_SQUAREFREE_AVERAGE_OBSTRUCTION.md`, SHA256 `7544a91ea0d53ab9d4a831e9689b1ea28ae91a9d6dc3a3abf7356687645fb01f`.

The root reviewer independently reconstructed the eight-prime derivative argument before the frozen report was supplied, including the purely finite-product error bound subsequently used in the report. The exact arithmetic was checked separately without importing author modules; the companion `ROOT_EXACT_POLE_BOUND.json` records those limited checks.

## Derivative bound

The eight distinct named primes are all congruent to plus or minus two modulo five. Their product is d=141013943161, with d congruent to one modulo five. The root numerator k=(d-1)/5 is coprime to d. For the full set of 256 squarefree divisors, the subset parity classes have size 128 each. Removing d leaves 127 even and 128 odd subsets. The fifth-root chord lengths therefore give the baseline d*A^(-1)*gamma^(-128), where A=2sin(pi/5)>1 and gamma=(1+sqrt(5))/2>8/5.

For each proper divisor a, put b=d/a. The root-angle displacement gives relative chord error strictly below 44/(35b). The exact sum of these errors is 86332773692/141013943161<2/3. Every signed product factor is at most the reciprocal of one minus its error. The elementary finite-product lower bound therefore bounds the full perturbation by a factor strictly below three. This proves
\[
d|\Phi_d'(\zeta)|<3d^2(5/8)^{128}<1/2000.
\]
The final strict rational inequality passed the independent integer check. No trigonometric floating point or search over roots is needed.

## Full finite-mixture conclusion

For every squarefree L divisible by d, the only pole of V_L at the chosen primitive d-th root is the reciprocal Phi_d summand. At the positive real point one, only the e=1 summand contributes a pole. The normalizer D(L) appears in both radial limits and cancels from the necessary ratio.

Eventual nonnegative coefficients would give the radial triangle inequality after subtracting a finite initial polynomial, forcing d*|Phi_d'|>=1. This contradicts the bound. Eventual nonpositive coefficients would contradict the positive radial limit at one. Thus infinitely many coefficients have each sign.

The periodic-tail refinement is also correct. Polynomial summands vanish in degrees at least L, all remaining reciprocal terms have periods dividing L, and their mean is 1/D(L). The primitive-root Fourier magnitude is K/D(L), where K>2000. Consequently the mean negative mass is greater than 1999/(2D(L)), and at least one coefficient in the period is below minus that bound. The first two residues of the tail are positive, so a negative index lies between L+2 and 2L-1. No particular negative index has been identified.

## Lineage and limits

The general pole/Fourier and negative-mass method already appears in w10's same-repository packet at commit `96c1569854090874e2fe296785bb217dbc508f45`. The repeated-ordinary-ones V identity already appears in w07's packet. The report credits both and does not rebrand their mechanism. Its separate contribution is the elementary eight-prime certificate and the exact conclusion for the opposite-Moebius finite mixture.

The result is about each fixed finite modulus in the stated family. It neither exhibits nor implies a negative stabilized coefficient at the growing cutoff, a negative complete repeated-ones block, or a negative A086811 value. It provides no Lean proof, full-sign resolution, or novelty assessment. These distinctions are necessary and are explicit in the reviewed source.
