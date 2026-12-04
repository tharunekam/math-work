# Review of the first excluded branch signatures on either mixed axis

Reviewed target: `w14_cubic_trace/after9/saturated_ramification.md`, using
the independently audited fixed-displacement and opposite-axis theorems.
The hypotheses are a projectively nonconstant rational-function grid, the
specified traces two and three, and a positive distinct rational
specialization. An isolated numerical grid is not constrained by this result.

Normalize one gap by the pointed cubic cover w^3=D(t)/D(t0). The rational
point over (t0,1) makes the constant field Q. Its nontrivial connected
normalization has genus r1+r2-2, where ri counts all geometric valuations
congruent to i modulo three, including infinity. Dividing all roots by w
gives nonconstant equivariant maps to the constant Fermat elliptic curve.
A constant equivariant rational map is the origin, so cannot encode a
finite positive root pair.

At a branch of type i the source tangent character is omega^i. The target
automorphism induced by scaling both roots by omega^(-1) has tangent
character omega at each fixed infinity flex. Its local degree e must
satisfy i*e=1 modulo three. Thus every type-two branch contributes at least
one ramification unit, yielding 2r1+r2>=6 by Riemann--Hurwitz.

In the equality cases (2,2), (1,4), (0,6), every nonconstant equivariant map
has exactly the same differential zero divisor: each type-two branch once.
The quotient of two pulled-back rational differentials is a constant in Q.
Taking suitable integer multiples makes their difference constant, hence
zero by equivariance. The finitely generated group of the three source maps
therefore has one generator and no translation term. This argument proves
cyclicity directly; it does not infer rational dependence merely from
proportional complex differentials.

That generator covers the real Fermat group. All its real critical values
are the unique real fixed flex, the origin. Away from that value its image
is open by the inverse function theorem and closed relative to the
complementary connected real interval by compactness. A real arc through
the given rational point ensures the image is nonempty. This proves
surjectivity without assuming the real map is an isogeny.

For a trace-three source, the reviewed real collision argument applied to
X=R-P and Y=S-P now forces their two integer multipliers to divide one
another. Equal multipliers repeat a companion; opposite multipliers give
an identically infinite old point. For a trace-two source, the three
integer multipliers are k-d,k,k+d. If d does not divide k, real torsion
collisions give the earlier contradiction. If d divides k, the pole-boundary
Sturm result excludes |k/d|>=5 at a real preimage of the origin.

For the three remaining absolute quotients 2,3,4, choose a branch of the
cubic normalization. Its residue field has degree at most six: the branch
set has at most six points and total ramification gives no residue extension.
At a possibly nonreal infinity flex, the principal parts of the three source
coordinates acquire cube-root-of-unity phases. Their product cancels in w,
and each disappears in the sum of cubes z. The boundary polynomial is
therefore exactly the rational degree-30 polynomial already proved
irreducible by independent finite reductions. Monicity forces the missing
root to specialize in the branch's residue field, impossible at degree at
most six. This step explicitly handles nonreal branch points.

Equality is therefore excluded. Finally r1+2r2 is divisible by three, from
the degree-zero divisor of D, so 2r1+r2 is also divisible by three. Its next
possible value is nine. Hence each prescribed axis has at least five
geometric branch places; at five the signature must be (4,1), and the
six-place signature (0,6) is excluded.

The later stronger cyclic-source and Picard-curve deductions are separate
work and are not assumed in this review. Full root solved: false. Official
Lean checker passed: false.
