# Opposite exponents: a uniform six-input fiber for 2^m+5

Scope: first-order differential uniformity in the exact canonical Galois field of order 2^(2m). For odd m≥5, δ(x↦x^(2^m+5))≥6. For even m, this exponent shares a factor 3 with the multiplicative group order. Thus for every m≥5 the exponent is not an admissible representative of A401119. These are ordinary mathematics and a complete but not yet Lean-verified source candidate (packet 144); they do not classify arbitrary exponents.

## The two affine coordinates

Let q=2^m, K=GF(q), E=GF(q²), and fix z∈E with z^q=z+1. Then c=z²+z∈K has absolute trace 1. Write each input uniquely Tz+u, T,u∈K. For F:x↦x^(2^k), expanding the normalized first derivative at increment 1 in the output basis F(z),1 gives a pair

    (G(T), T²c+T+1+A_T(u)),  G(T)=(T+1)F(T),
    A_T(u)=(T+1)F(u)+u²+Tu.

The map A_T is F₂-linear and its kernel contains 0 and 1. For d≠0 with G(T+d)=G(T), the condition for an equal full output from (T,u),(T+d,v) becomes

    A_T(u)+A_(T+d)(v)=d²c+d.

If F(d)≠d, this equation has EXACTLY q ordered solutions. One verification uses additive characters: write χ(x)=(-1)^Tr(x) and F=J² in the sense F(v)=(Jv)². A frequency a annihilating both images must annihilate the difference d(F+I), so ad belongs to the dual fixed field. In the coprime case Fix(F)=F₂, its only possible nonzero value is a=1/d; combining either kernel equation with G(T+d)=G(T) forces d=1. Equivalently the full, all-k character calculation (source theorem opposite_cross_offset_exact) yields q*(1−[F(d)=d]χ(1/d)). Thus any nonexceptional equal-G pair has a common output. If one A_T kernel also contains h≠0,1, this output has ≥4+2=6 distinct canonical derivative inputs.

## Simultaneous trace constraints when F(w)=w⁴

Choose a three-dimensional binary subspace of ker Tr, possible since odd m≥5. The sum of the cubes of its seven nonzero points is 0: expanding (ax+by+cz)^3 leaves no coefficient with an odd total across all eight binary triples (the cubic map has binary degree at most two). If every nonzero cube had trace 1, their seven traces would sum to 1, a contradiction. Consequently choose w≠0 with Tr w=Tr(w³)=0. Since Tr(1)=1, w³≠1.

Solve h²+h=w³; thus h≠0,1. Define T=w⁴/(w⁴+w), which is neither 0 nor 1. The identity

    (h⁴+h²)/(h²+h)=h²+h=w³=F(w)/w

gives A_T(h)=0. This particular identity makes the extra input pair uniform across every odd m≥5.

Because Tr(w)=0 and Fix(F)=F₂, solve F(v)+v=F(w). The candidate source supplies two explicit Artin–Schreier preimages, so it does not need an unevaluated existence assumption. Put η=(F(w)+w)/(wF(w)), y=ηv and d=1/y. The equations

    (T+1)η=1/F(w),    F(T)F(η)=1/F(w),
    F(T)F(y)=(T+1)y+1

give G(T+d)=G(T) by multiplying the last equation by dF(d). The shift d is nonzero. If d were F-fixed, d=1; but G(T+1)=G(T) implies F(T)=T, impossible for T≠0,1. The coordinate pair count above supplies a common output. Its distinct inputs include four points on the T slice, differing by 0,1,h,h+1, and two points on the T+d slice, differing by 0,1.

For even m, 3 divides q−1 and 6, hence divides q+5; it also divides q²−1. This argument deliberately asserts no quantitative derivative bound for that nonunit case.

## The reusable coprime-index criterion

If gcd(k,m)=1 and m is odd, take a≠0 with Tr(a)=0. Write a=h²+h. Then

    (F(h)+h²)/(h²+h) = R_k(a) = sum_{j=1}^{k-1} a^(2^j-1).

If R_k(a)≠0, there is a unique w≠0 with w^(2^k−1)=R_k(a). If Tr(w)=0, the same T and partner argument proves δ≥6. Indeed Tr(w)=0 excludes w=1 (hence F(w)=w), and equal-G shifts are nonexceptional as above. If R_k(a)=0 then h lies in Fix(F/square) and slice T=0 already has extra kernel; when gcd(k−1,m)>1 its size is ≥8 for odd m. Thus for gcd(k,m)=gcd(k−1,m)=1, a necessary condition for δ≤4 is Tr(R_k(a)^e)=1 on EVERY nonzero trace-zero a, where e=(2^k−1)^(-1) modulo q−1. This is a concrete Boolean obstruction, not a claimed all-k exclusion.

Related work: Zhou, Du, Qiao and Yuan (2024), https://arxiv.org/abs/2409.11693, treat *second-order zero differential uniformity* of several powers including q+5. The assertion and source above concern an ordinary first-order increment-1 fiber. We make no literature-priority claim.
