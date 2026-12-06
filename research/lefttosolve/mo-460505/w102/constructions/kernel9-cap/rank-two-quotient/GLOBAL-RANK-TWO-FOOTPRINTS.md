# Exact global exterior footprints for all free rank-two host types

Conditional on the regular ternary translation model (2187,3,27), residual elementary-nine normal form (beta,gamma)=(0,0). Extends REPEATED-ORBIT-CLASSIFICATION.md and B2-EXACT-ORBIT-PACKING.md at 5b24ef4b7c4d9f03d260bfa83c3b54c639d8e7da. Applicable to every remaining W_J=6 parameter row, not just A=0,B=2. No unrestricted root verdict.

Write the field coordinates (h,r,u,t) and exterior orbit label (c,d)=(h+u^2/t,r). Use the four projective chart representatives t0=1+i, t1=1-i, t2=t0+t1=-1, t3=t0-t1=-i in F9=F3[i], i^2=-1. For a rank-two host U, projection to T is surjective and U intersect E is a vector line. Its four chart footprints are the multisets of the three normalized exterior direction labels in each chart.

## Disjoint from H, r-zero E-key

Fix a nonzero normalized u representative z for its E-key, and its pencil functional lambda with r=lambda(t). The E-intersection is spanned by p=(h_p,0,z,0). The unique K translate with h_p=0 exists because g_w(p) adds wz to h_p. No nonidentity K element preserves that normalized E-line, so the stabilizer of each such three-space is trivial. Choose a linear section (h(t),lambda(t),u(t),t) of the t projection. Its ambiguity is adding a scalar functional times p, and therefore u(t) can be specified uniquely by its two basis values modulo F3*z; h(t) is unaffected. There are precisely 3^2*9^2=729 normalized three-spaces up to K-translation for this fixed key and functional.

Their exact four c-multisets are
    M_t = { h(t)+(u(t)+jz)^2/t : j in F3 },
where h,u are linear and u's basis representatives are taken modulo F3*z. All r labels in chart t equal lambda(t).

The induced linear map t -> u(t) mod F3*z is either zero, giving four repeated charts, or nonzero, giving precisely one repeated chart (its kernel). This follows from the quadratic equality criterion in the earlier repeated-orbit theorem. For a fixed repeated chart in the nonzero case, there are exactly two possible quotient maps, negatives of each other. Changing u to -u preserves every M_t, by changing j to -j. These are distinct normalized three-spaces because the nonzero quotient maps differ.

For a fixed quotient map, the multiset in each chart is the translation by h(t) of a prescribed multiset. The translation stabilizer is trivial: if there is a repeated point, its unique repeated point must be fixed; otherwise a nontrivial translation would make a three-point set an affine line, whose sum is zero, while the quadratic triple has signed sum -z^2/t !=0. Therefore the footprints on t0,t1 determine h(t0),h(t1) uniquely and hence determine the whole four-chart array.

Consequently for each fixed key, functional, and chosen single repetition chart there are **exactly 81 distinct simultaneous footprint arrays**, every one arising from exactly two normalized three-spaces. The inadmissible four-repeat case has 81 arrays, each of multiplicity one. This replaces the independently allowed 9^4=6561 local footprint choices for a specified repetition chart by just 81 actual simultaneous choices, a factor of 81. In a realized geometry the four-repeat branch is impossible by the earlier short-count argument. In all counts here the cap and other hosts have not yet been imposed.

Equivalently, a proposed four-chart multiset array can be tested without searching h_p: write each local multiset as A_t+B_t*j+C_t*j^2, where C_t=z^2/t, and enumerate its possible (A_t,B_t). Recover u(t)=t B_t/(2z) and h(t)=A_t-u(t)^2/t, then require both recovered maps to be linear on the four specified t representatives. This is necessary and sufficient for the abstract three-space footprint, not for its inclusion in a geometry.

## Through a fixed J-short q

Let U intersect E be the line spanned by (q,0,0,0), with q a chosen J-short. For a free rank-two U through J, r=lambda(t) is fixed by the pencil functional. Translation by K makes u(t0)=0 uniquely, because t0!=0, with no other ambiguity except adding the fixed q line to the section. Thus h(t0),h(t1) are arbitrary modulo F3*q, and v=u(t1) arbitrary in F9. There are 81 normalized three-spaces. The exterior c footprint in chart t is the affine line of direction q with intercept c_t=h(t)+u(t)^2/t modulo F3*q.

Write [x]_q for the quotient class modulo F3*q. The exact residual conditions on the four line intercepts are
    (c2-c0-c1, c3-c0+c1) = ([i*v^2]_q, [-v^2]_q),
since 1/t2-1/t1=i and 1/t3+1/t1=-1. All arithmetic here is in the quotient where appropriate. The map s -> ([i*s]_q,[-s]_q) is injective: if its two components vanish then s and i*s are on the same F3 line, forcing s=0 since i has no eigenvalue in F3. It is therefore bijective on the nine elements. The possible residuals come precisely from s in {0,1,-1,i,-i}. Each c0,c1 can be arbitrary in the three-element quotient.

There are **45 distinct globally compatible four-line footprints**, rather than the 81 independently allowed line choices. Nine (the zero residual) have multiplicity one and 36 have multiplicity two. The derivation holds for any q !=0, in particular either large-character J short.

## Through a fixed outside-J short (D,1,0,0)

Choose the section with r(t)=0 uniquely by subtracting the fixed short. Then normalize u(t0)=0 by the unique K translate. Now h(t0),h(t1) range over F9 itself, and v=u(t1) over F9. There are 729 normalized three-spaces. In each chart exactly one exterior label occurs in each r cell d, with c(t,d)=c_t+Dd. The four intercepts satisfy the exact same residual conditions but in the field itself:
    c2-c0-c1=i*v^2,  c3-c0+c1=-v^2.
Thus there are **405 distinct four-chart footprints per fixed slope D**, 81 of multiplicity one and 324 of multiplicity two. These simultaneously constrain the previously unmodeled outside-J rank-two orbits in B2.

## Disjoint from H, r-nonzero E-key

Normalize the E-line generator to p=(h_p,1,z,0) where z!=0, and use the unique K translate that sets h_p=0. Subtracting a scalar functional times p sets the section r(t)=0 uniquely. Now h(t),u(t) are arbitrary linear F9-valued maps, giving 9^4=6561 normalized three-spaces for this fixed z.

The footprint c(t,d)=h(t)+(u(t)+dz)^2/t has exactly one label in each r cell d. Its quadratic coefficient is C_t=z^2/t, so for any proposed four graphs the local fit is immediate. Extract B_t=(c(t,1)-c(t,-1))/2, recover u(t)=t B_t/(2z), and recover h(t)=c(t,0)-u(t)^2/t. Require the local quadratic fits and linearity of h,u on the four t values. This is an exact necessary and sufficient inverse. In particular the footprints are injective on normalized three-spaces: **6561 distinct simultaneous arrays**, each with multiplicity one. The sets for z and -z agree (replace u by -u), although the normalized E keys themselves differ.

## Verification and scope

An independent Python enumeration gave 729 r-zero normalized three-spaces and 405 distinct arrays for each of the four z directions, with 81 arrays in each of the five repetition categories, and the J catalogue counts 81/45 for both q. The independent JS verifier additionally reconstructs the r-zero arrays from every pair of first-two-chart multiset coefficient fits, checks exact set equality, reconstructs the J and outside-J catalogues from the field residual conditions, and checks the unique inverse for all 8*6561 r-nonzero arrays. All assertions passed. The source is verify-global-rank-two-footprints.mjs at ea2d542fc848383bd03b7dc71f55b499223e376f, Git blob 9d33fccd7426b3f35905e1fc22c103517b0d124e, read back exactly.

These catalogues permit global finite footprint packing without treating the four charts as independent. A surviving packing still needs simultaneous short-cap constraints, the remaining hosts, pair-orbit uniqueness, and ambient incidence checks. None of the counts constitutes a complete root proof or Lean acceptance. No construction reservation or public ownership record was changed.
