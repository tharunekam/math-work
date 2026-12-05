# Rectangle directions and the global three-term progression count in affine cubic Bose pair sums

Let E=F_(q³), F=F_q, θ∈E of degree three, and S=(θ+F)·(θ+F). Use multiplicative coordinates for modular additive logarithms. The count below is for ordered nonconstant progressions (z,hz,h²z), with h≠1. There are

    q³/8 + O(q^(5/2))

such progressions, uniformly in q and θ, although no nonconstant four-term progression exists. At each fixed h there is at most one three-term progression. The nonexistence of length four and the analogous ordinary-integer lifting obstruction follow independently from the kernel proofs in BoseIntegerFibers.lean.

## Rectangles exist in just one shift-direction class at a time

Let L extract the θ² coefficient in the cubic power basis, U={z:L(z)=1} and W=ker L=span{1,θ}. For two nonidentity shifts h,s with a rectangle in U, no shift can be a nonidentity scalar. Put X=1/(h−1), Y=1/(s−1), and w=z(h−1)(s−1) for its base z. The three elements w,wX,wY lie in W: subtract the relevant monic-plane equalities for z,hz,sz,hsz. Since w≠0, the field elements 1,X,Y are linearly dependent over F, while X,Y are both nonscalar. Thus X,Y determine the same projective direction in E/F. Equivalently every nonzero-side rectangle has both directions in a single one of q+1 classes. The true-shift class is [θ]. The q others have representatives β=θ²+tθ, t∈F, as in BoseEllipticShiftPeriods.md.

In such a class write h=(β+i)/(β+j), s=(β+a)/(β+b), with i≠j, a≠b. The unique ambient-plane rectangle has the four entries Z(j,b),Z(j,a),Z(i,b),Z(i,a), where

    Z(i,j)=D(β+i)(β+j),    L(D)=L(Dβ)=0,    L(Dβ²)=1.

These three linear equations have a unique solution: 1,β,β² form an F-basis and the multiplication pairing (x,y)↦L(xy) is nondegenerate. Conversely divide the base of any ambient rectangle by (β+j)(β+b); the mixed second difference gives L(D)=0, a first difference then gives L(Dβ)=0, and the monic normalization gives L(Dβ²)=1. In the true-shift class take β=θ, D=1, so all the displayed entries belong to S.

For an off class put g=X³+g₂X²+g₁X+g₀=minpoly(θ), k=g₂−t, ω=t k−g₁, c₃=−kω−g₀. Then D=(θ+k)/c₃ and

    Z(i,j)=K_(i,(j+ω)/c₃),

where K is the monic pencil in BoseEllipticShiftPeriods.md. Indeed (θ+k)β=ω(θ+k)+c₃; this proves D(β+j)=1+((j+ω)/c₃)(θ+k). The q×q splitting matrix A_ij=1_{Z(i,j)∈S} is symmetric. A rectangle with the prescribed directions in the actual pair cloud exists exactly when the four indicated matrix entries are 1. Directions with three-term progressions correspond exactly to i≠j for which A_ii=A_ij=A_jj=1, since their three sites must be Z(j,j),Z(i,j),Z(i,i). This works even when direction signs repeat or coincide in a general rectangle.

## Which vertices have loops

Let x=i+ω. The two lower coefficients of the diagonal monic quadratic Z(i,i) are

    b=t+x²/c₃,    d=k x²/c₃+2x−ω.

In odd characteristic its discriminant is

    x⁴/c₃² + (2t−4k)x²/c₃ − 8x + t²+4ω.

It is never a square over the algebraic closure: its cubic coefficient vanishes while its linear coefficient is nonzero, impossible for the square of a quadratic in odd characteristic. Thus the number of loops m_t is q/2+O(√q) by the quadratic Weil bound, including O(1) root corrections.

In characteristic two put x₀=sqrt(t c₃), y=x−x₀. At y=0 the quadratic is a double. Otherwise its splitting test Tr(d/b²)=0 reduces by Frobenius invariance of the trace to Tr(γ/y)=0, where

    γ = sqrt(k c₃) + (c₃² g₁)^(1/4),    γ⁴=c₃²(k²+g₁).

It follows that exactly one type, determined by k²=g₁, has all q loops. Every other type has exactly q/2 loops, since inversion permutes F×.

## Counting edges with both endpoints looped

For odd q fix a loop vertex i and count looped neighbors j. Expand the two splitting indicators, one for the loop quartic in j and one for the degree-two column with fixed i. The latter has two distinct projective branch values. Choose a finite odd-multiplicity geometric zero of the nonsquare quartic. It is a branch of at most two columns by the degree-two incidence bound in BoseHigherShiftPencils.md, unchanged by the affine reparametrization to j. At every other column, the product of the two discriminants is still nonsquare. Each nonempty character term therefore has O(√q) sum uniformly; correcting root sites costs O(1). Every such i has q/4+O(√q) looped neighbors. The at most two exceptional i contribute O(q) to the aggregate. Multiplying by m_t and subtracting the diagonal shows the type contributes q²/8+O(q^(3/2)) ordered progressions.

For the ordinary binary types t≠0 whose loop test is nonconstant, the column branch values are pairwise distinct by the full-rank trace classification. Apart from at most one matching branch, the column and loop tests have different simple poles: the product character is associated with an Artin–Schreier function having both simple poles. Its sum is O(√q); each individual indicator has mean one half, with at most bounded exceptional base values. This gives the same q²/8+O(q^(3/2)) estimate. For the type with all loops the number is O(q²), sufficient for the total.

The remaining binary table t=0 is explicitly a nondegenerate symmetric bilinear form on the F₂-vector space F, with an edge meaning orthogonality. Indeed in terms of the permutation W_i=1/sqrt(i+g₁), continued by 0 at i=g₁, its incidence test is Tr(c₃ γ(W_i) W_j²)=0, with γ the linearized permutation from BoseEllipticShiftPeriods.md. Symmetry is automatic from Z(i,j)=Z(j,i); nondegeneracy follows from the permutation of both trace labels and the nondegeneracy of the field trace pairing. If every vertex is looped, the number of ordered edges with distinct endpoints is q(q−1)/2. Otherwise the looped vectors form a hyperplane H of size m=q/2. The restriction to H is alternating and its radical has dimension at most one since the full form is nondegenerate. Thus the radical has size ρ=1 when log₂q is odd, ρ=2 when log₂q is even, by parity of the rank of an alternating form. There are m(m+ρ−2)/2 distinct ordered looped pairs with an edge: each radical vector pairs with m elements, each other vector with m/2, and m diagonal pairs are removed. This provides the exact t=0 count as well.

Add the q(q−1) progressions from the true class. With at most a bounded number of exceptional off tables and q ordinary tables the result is q³/8+O(q^(5/2)). It is a modular statistic. Arbitrary integer lifts can break midpoint equalities by carries; the cube-free property still transfers exactly, and the q(q−1) true directed progressions on complete lifts survive through 2a,a+b,2b.

The companion checker exhausts every ratio in eleven fields, checks all predicted ordinary and exceptional binary loop counts and every three-term progression, and verifies that all 532,032 observed labeled nonzero rectangle faces have both directions in the same class. This is a finite-model result and leaves the arbitrary infinite Erdős 41 implication open.
