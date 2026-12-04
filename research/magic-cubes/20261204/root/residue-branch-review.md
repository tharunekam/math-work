# Residue certificates and characteristic-zero branch places

This note supplies the precise specialization argument for the radical
certificates in this archive. It supersedes any statement that a simple zero
of a reduced rational function, without an additional regular-denominator
hypothesis, must individually lift to a simple zero by Hensel's lemma.
The certified residue computations and resulting branch-count exclusions
remain valid by the following argument.

Let F be a nonzero characteristic-zero rational function, and choose a
nonarchimedean place of its coefficient field. Remove its constant Gauss
valuation and reduce to a nonzero rational function over the residue field.
Factor the characteristic-zero numerator and denominator over an algebraic
closure of the completed field. At a finite geometric residue a, the order
of the reduced rational function is the sum of the signed orders of all
characteristic-zero zeros and poles in that residue disk. Roots outside
the unit disk contribute only to the constant Gauss factor or the point at
infinity. Cancellation between reduced numerator and denominator is already
accounted for in this signed sum.

Thus a reduced order not divisible by three requires at least one
characteristic-zero place in that disk whose order is not divisible by
three. Three distinct residue disks with simple zeros yield at least three
distinct geometric branch places of the connected radical cover y^3=F,
even if a particular residue zero splits or collides with a pole upstairs.
Such a cover has genus at least one and cannot be contained in a rational
function field. This is the conclusion needed in the rational-cover
exclusions; an individual simple Hensel lift is stronger than necessary.

For the canonical elliptic extension s^3=g=(u^3-1)/d there is an even more
direct argument. After adjoining a cube root of unity, if a cube root z of
F belongs to the extension then sigma(z)/z is a constant cube root of unity.
Consequently z=s^e h for e in {0,1,2} and h in the old function field, so
F=g^e h^3. Primitive Gauss reduction preserves this identity up to a nonzero
constant. Its residual divisor has orders divisible by three outside the
zeros of u^3-1 and infinity. One certified simple residue away from those
places contradicts the identity, irrespective of numerator-denominator
cancellation at that residue disk.

The updated proofs `global_after6/six_rational_radicals.md` and
`w14_constructive/elliptic-seed.md` use these arguments. The independently
reproduced formal-series derivatives certify the stated residual orders.
Earlier exact simple-zero certificates can be read with this weaker and
sufficient specialization conclusion whenever regular integral evaluation
has not separately been proved. The independently implemented dual-number
check in `root/descending_cube_audit.py` has unit denominators at every step,
so its direct Hensel interpretation is also justified.

These are auxiliary family exclusions. They do not supply a root witness,
a global impossibility theorem, or a Lean checker pass.
