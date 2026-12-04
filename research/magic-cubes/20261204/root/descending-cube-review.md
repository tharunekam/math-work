# Independent review: descended cube values on an arbitrary rational cover

Reviewed statement: `highrank_after7/descending-cube-values.md`. The prior full
generic rank, saturation, and natural-column classification are prerequisites.
This is a complete ordinary argument for the stated family restriction, with
exact auxiliary arithmetic. It is not a Lean receipt for the root conjecture.

## Accepted scope

For the moving Fermat-multiple configuration (1,4,16), let
`Q(u) ⊂ Q(t)` be any rational change of parameter. A new column whose roots
are rational functions in `t` cannot have even one cubed entry in `Q(u)`:
if it does, all three roots descend to `Q(u)`, where the earlier full generic
classification leaves only the original columns. No degree bound on the
parameter change is imposed. Numerical specializations, other six-root
configurations, and columns whose cube values genuinely generate an extension
are outside this conclusion.

## Geometric reduction

One descended cube value forces the other two to descend, by the fixed row
gaps. Over the complex constants, their radical compositum is an elementary
abelian 3-extension inside a rational function field. Lüroth's theorem makes
its intermediate curve rational. A commuting group of 3-elements in
`PGL_2(C)` fixes the two fixed points of any nonidentity element individually;
after putting them at zero and infinity it consists of scalar maps. Thus this
elementary abelian group has rank at most one. Regularity of `Q(t)/Q` ensures
that both the extension degree and invariant-function descent survive the
constant extension. The roots have the form `z_i = w^e_i r_i`, with
`w^3=h ∈ Q(u)`, `r_i ∈ Q(u)`, and `e_i ∈ {0,1,2}`.

A nontrivial rational cubic radical cover has precisely two geometric branch
points, by Riemann--Hurwitz. Their valuation residues are 1 and 2 modulo 3.
Because Galois preserves these residues, both branch points are individually
rational. This justifies a representative `h=c ℓ_a/ℓ_b` over Q; it does not
silently assume that a conjugate quadratic branch pair is split.

If the sum of the three characters is zero modulo 3, the weighted elliptic
coordinates descend to `Q(u)`. The full generic group theorem, including
saturation, puts those coordinates in `Q(u^3)`. Recovering the cubed root
ratios and then using a nonzero row gap puts all three cube values in
`Q(u^3)`. A nontrivial radical of such a function either has a branch orbit of
size three away from zero and infinity or is a constant radical. The former
has positive genus; the latter cannot lie in a regular rational function
field unless it is trivial. This case therefore descends completely.

## The unequal-character case

A nonzero character sum means exactly two exponents agree. At a branch where
the old lower roots are finite, a negative valuation of one cube value would
force the same negative valuation for all three, since their differences are
finite. Their distinct residues modulo 3 make this impossible. Hence all
three cube values are finite, and every nonzero-character value vanishes.

If the repeated character is nonzero, a row gap vanishes. If the repeated
character is zero, its two roots are rational functions over the old base.
At a finite rational branch with all old lower roots nonzero, the remaining
root is zero and the gap equation gives a rational Fermat equation of
exponent three. The known exponent-three theorem forces an old-root
coincidence and hence again a zero row gap. Exact rational factorization and
an independent PARI `nfroots` calculation agree: the lower roots have no
finite rational zeros, their only finite rational pole is -1, and every
nonzero pair gap has finite rational zero set `{0}`. Thus the branch pair is
one of `{-1,0}`, `{-1,infinity}`, `{0,infinity}`.

## Independent local obstruction

At a simple zero theta of a gap between distinct characters, the chosen
Möbius representative of h is a unit. Both terms in the gap equation have
valuations divisible by three. A difference of valuation one requires equal
term valuations and cancellation of leading coefficients, so `h(theta)` is
a cube in the residue field. This reasoning allows poles in the separate
terms and does not presume their leading valuation is zero.

The two relevant gaps are those incident to row 1. Modulo 19 each has simple
zeros on both irreducible cubics `u^3+2` and `u^3+6`. Hensel lifting gives a
characteristic-zero simple zero in an unramified cubic extension of Q_19.
The representative's numerator and denominator are units at it. If its
value were a cube, the valuation of its scalar c would be divisible by
three. Removing that uniformizer cube and taking the finite-field norm
eliminates the unknown unit scalar, because its norm is its cube.

For the three branch pairs, the necessary norm residues are respectively
`1/2`, `5`, and `2` in F_19. Their sixth powers are `11`, `7`, and `7`, so
none is a cube. Reversing a pair only inverts the residue and does not
change the obstruction. Every singleton character has an incident gap
among the two checked gaps, so no exponent pattern is omitted.

`root/descending_cube_audit.py` independently implements dual-number
arithmetic over F_19, beginning with the cubed roots `(s,1)` and performing
four rational doublings. It imports no author's arithmetic code. It finds
the simple-zero derivatives `9,14` at `s=-2` and `12,6` at `s=-6`, checks
the irreducible cubics by exhaustive root enumeration, and reproduces all
three norm obstructions. Its receipt is `descending_cube_audit.json`.

The independent residue certificate only needs these simple gap zeros; it
does not need the stronger claim that an entire high-degree cover polynomial
has squarefree reduction. The exact rational-root classification is supported
separately by the two recorded characteristic-zero calculations.

Conclusion: the descended-cube-value theorem has a complete argument within
its stated scope. **Full root solved: false. Official Lean checker pass: false.**
