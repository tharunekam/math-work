# Exclusion of nonabelian exponent-three order-27 linear symmetry

## Statement and scope

In the conditional regular ternary translation model on F3^7 with uniform three-point lines and 27-point triangle hulls, the linear automorphism group has order dividing nine. This completes the order-27 exclusion started in ORDER27-EXPONENT9-EXCLUDED.md. It is not a disproof of the registered existence question, nor an obstruction to all translation witnesses.

Use the preceding linear symmetry results: each nonidentity order-three element fixes exactly a vector host of dimension three, with precisely four fixed short directions; the short directions form a 112-point projective cap; the restriction of a linear stabilizer to a vector host lies in a cyclic order-three group, whose nonidentity elements have a single Jordan block of size three. The previous bound gives group order dividing 27 and excludes groups containing order-nine elements if their order is 27. Elementary abelian order 27 is already excluded. It suffices to handle the nonabelian exponent-three group G of order 27.

## 1. Common fixed host and quotient

The center and commutator subgroup of this group coincide and have order three. Indeed the center of a finite 3-group is nontrivial; a cyclic central quotient forces the group abelian, so its center has order three and its quotient is elementary abelian of order nine. Any subgroup of index three is normal and contains the commutator. Choose a central generator z and let H=Fix(z). The entire group preserves H. The action on Q=V/H is faithful: a nonidentity kernel element would have T-I of rank four, but its image would be contained in the three-dimensional H.

For elements s fixing H pointwise write T_s in blocks [I B_s; 0 I+A_s] in a splitting of H and Q. For nonidentity s its fixed space is exactly H, so the map x -> (B_s x,A_s x) on Q is injective. Also A_s^2=0 because (T_s-I)^3=0 and H=ker(T_s-I); equivalently (T_s-I)^2 V is contained in H. For two commuting such elements s,t, comparison of products gives A_s A_t=A_t A_s and B_s A_t=B_t A_s. The quotient of their product differs from I by A_s+A_t+A_s A_t, whose square is 2 A_s A_t. This must vanish, including when the product is identity. Consequently A_s A_t=0. For x in ker A_s, B_s A_t x=B_t A_s x=0 and A_s A_t x=0; injectivity of (B_s,A_s) forces A_t x=0. Exchanging s,t shows they have the same kernel and the same rank.

If G fixes H pointwise, apply this to z and every nonidentity element. Their A_s share a common kernel K and all images lie in K (use A_s^2=0). Hence all products A_s A_t vanish, making the faithful quotient action abelian. This is impossible.

Thus the kernel E of restriction to H has order nine, contains z, and is elementary abelian. Choose h in E outside <z> and g outside E so that g h g^-1 = h z and g z g^-1=z (replace a generator by its inverse if necessary). The nontrivial conjugation follows from nonabelianness. The nonidentity elements of E have common kernel K on Q and common rank r in {1,2}. For any two such elements, A_s A_t=0 and the quotient map E -> End(Q), s -> A_s, is additive. On K, L_s=B_s|K is additive in s and injective for each nonidentity s.

## 2. Rank two is impossible

If r=2, K has dimension two and each nonzero A_s induces an isomorphism Q/K -> K. Set C=A_h A_z^-1 using these induced maps. The action P of g on K conjugates C to C+I, because z is central and h maps to hz. Taking traces in F3 gives 0=2, a contradiction.

## 3. Complete rank-one normal form

Now K has dimension three and Q/K has dimension one. Fix a nonzero generator of Q/K and use a coordinate t in F3 for it. Write a_s for A_s applied to a chosen lift of t=1. The map s -> a_s is additive and injective. The maps L_s:K -> H are invertible for s nonidentity. Identify H with K via L_z and set C=L_z^-1 L_h. The equality B_h A_z=B_z A_h yields a_h=C a_z. Every C-jI for j in F3 is invertible, by the invertibility of L_(h z^-j). Hence C has irreducible cubic characteristic polynomial and K may be identified with the field F=F27, with a_z=1 and C multiplication by theta.

The action P of g on K preserves a_z (the quotient coordinate t is fixed) and conjugates C to C+I, by the transformation laws for L_z and L_h under g. Its action on H, after identification by L_z, is the same P. Thus P is the field automorphism sigma with sigma(theta)=theta+1: apply the conjugation formula to each polynomial in C on the cyclic vector a_z. The monic characteristic polynomial of C is invariant under translation of its variable by 1. Comparing coefficients gives theta^3-theta=c for c in {1,2}; both choices are included below. Define A=span_F3(1,theta).

In coordinates (u,k,t) in F x F x F3, an element of E labelled a in A acts by k -> k+at and u -> u+ak+b_a t. An invertible linear shear u -> u+M(k) allows arbitrary changes M(1), M(theta) to the two generator constants. Choose them so the constants become -1 and -theta^2 respectively. The resulting transformations for every a in A are
    T_a(u,k,t)=(u+ak-a^2 t,k+at,t).
This follows by direct multiplication, since -2ab=ab in characteristic three.

The remaining generator g has k -> sigma(k)+dt and u -> sigma(u)+B(k)+et. From g^3=1 we have d+sigma(d)+sigma^2(d)=0. This trace-zero subspace is exactly A: the trace of 1 and theta is zero, and the trace of theta^2 is 2. Multiplying g by T_-d removes d without changing its conjugation on E or its order. With d=0, comparing g T_a and T_sigma(a) g gives B(a)=0 for all a in A. Thus B(k)=r ell(k), where ell extracts the theta^2 coordinate, which is sigma-invariant. Cubing g now gives trace(r)=trace(e)=0. The image of sigma-I is A (kernel F3 and dimension two). A further linear coordinate change u -> u+v ell(k)+w t leaves all T_a unchanged and replaces r by r+v-sigma(v) and e by e+w-sigma(w). Choose v,w to cancel them. This gives the complete normal form
    g(u,k,t)=(sigma(u),sigma(k),t).
No restriction to an arbitrary choice of generators or an assumed splitting of G is made: each change above is an invertible coordinate change or a replacement by an element of the same exponent-three group.

## 4. Required chart orbits

The central element z is T_1 and (T_1-I)^2(u,k,t)=(t,0,0). Thus every short direction outside H has t nonzero, since otherwise its z-orbit consists of three distinct collinear projective points. There are four shorts in H, and all 108 others have unique representatives with t=1.

Every element of E except identity fixes H pointwise and no outside point. Each of the 18 elements outside E has exactly four fixed short directions, one in H (its restriction is a nonidentity cyclic permutation of the local host with one fixed projective direction) and three outside H. A stabilizer of a direction outside H cannot contain z. Any subgroup of G of order at least nine contains z, so an outside stabilizer has order one or three. Consequently, counting incidences between nonidentity elements and their fixed exterior short directions, there are 18*3/2=27 exterior shorts with stabilizer order three. The remaining 81 have trivial stabilizer. The invariant cap therefore requires three orbits of size nine and three of size 27 in the chart.

## 5. Exhaustive chart obstruction

Write w=u+k^2 at t=1. Then T_a is translation k -> k+a with w fixed, and g acts by sigma on w and k. Hence the chart orbits are exactly the sets
    {(sigma^i(w)-(sigma^i(k)+a)^2, sigma^i(k)+a) : i=0,1,2; a in A}
for w in F and one k representative per coset of A. Their union partitions the 729 chart points. Deduplicating gives nine size-nine and 24 size-27 orbits for each c. For distinct chart points (u,k),(v,l), the third normalized point on their projective line is (-u-v,-k-l). A cap cannot contain it. This test ignores all four shorts in H, making it a necessary test independent of their choice.

The JavaScript verifier enumerates the exact explicit orbit formula and independently checks every unordered triple of size-27 orbits by all physical point pairs in their union. For each c it checks all 2024 triples, and none passes. Nine of the 24 large orbits pass individually and 27 of their pairs pass; all nine small orbits pass individually. The independent Python BFS of the group generators constructs the same 33-orbit partition by saturation, then records all forbidden sets of up to three orbit labels from the 729 choose 2 chart pairs. With no H-point restrictions, it also finds zero cap-compatible triples of size-27 orbits for both c. Therefore the required three large orbits cannot exist.

Source and reproducibility: heisenberg_cap.js at 3543e27681bf969bc337a270accc177bda363eae (blob 016e6cbc4924f152e43f7eb63b40fa7a59ae74c9; exact text read back). Run node heisenberg_cap.js. Output for both c=1,2: small=9, large=24, smallSingles=9, largeSingles=9, largePairs=27, checked=2024, largeTriples=0. The independent local Python replay includes the optional host quadrangle restrictions, and also runs without them. No resource-deferred cases.

This proves that the nonabelian exponent-three group of order 27 is impossible. Combined with the previous order bound and the other order-27 exclusions, the linear stabilizer has order dividing nine. No implication to the full unrestricted existential theorem is asserted. No hosted signed placement intervals are changed.
