# A 27 bound on the linear symmetry group

This is a direct sequel to ELEMENTARY-ABELIAN-AUTOMORPHISM-OBSTRUCTION.md (db6f1d6e7f49542d388bfd42b245522766728a8a) and LINEAR-AUTOMORPHISM-OBSTRUCTION.md. In the conditional regular F3^7 translation geometry with (2187,3,27), the entire linear symmetry group G has order dividing 27. Any elementary abelian order-nine subgroup of G is self-centralizing, and any element of order nine has centralizer precisely its own cyclic group. Neither a nontrivial symmetry nor the existence of a translation group is assumed for the original registered statement; this is not a root resolution.

## 1. Faithful quotient of dimension four

The earlier theorem proves G is a 3-group. The action on 109 vector hosts has a fixed host H. Consider G -> GL(V/H). Its kernel, if nontrivial, contains an element T of order three. The map T-I then has image in H and rank at most three. But the fixed-space theorem in the immediate predecessor gives ker(T-I) of dimension exactly three, so T-I has rank four. This is impossible. The quotient representation is faithful, stronger than the earlier embedding into the product of the host restriction and quotient representations.

A 3-group acting linearly on a nonzero finite vector space over F3 has a nonzero common fixed vector: the number of fixed vectors is congruent to the total number of vectors modulo 3 and includes zero, hence is at least three. Induction in successive quotients supplies a complete invariant flag. Thus the faithful four-dimensional quotient image P of G is conjugate into the group UT(4,3) of upper unitriangular matrices.

## 2. Order-nine centralizers

Any element T of G of order nine is unipotent with largest Jordan block size at least four and at most seven. Write T=I+N. Then T^3=I+N^3 is nonidentity of order three. If the largest block size were at most six, (N^3)^2=0 would violate the no-square-zero theorem. Therefore N has one block of size seven.

The full linear centralizer of T consists of the invertible polynomials in N of degree below seven. To see this, choose a cyclic vector e such that e,Ne,...,N^6e is a basis. A commuting endomorphism is determined by its image on e; a polynomial in N has any prescribed image on e and commutes with N. Invertibility requires nonzero constant term. A 3-power order element in this centralizer has constant term 1, since the two-element multiplicative group of F3 has no nonidentity element of 3-power order.

Every order-three element in this centralizer has form
```
I+a3 N^3+a4 N^4+a5 N^5+a6 N^6,
```
because cubing a polynomial in characteristic three leaves only the constant term and the terms a1^3 N^3 and a2^3 N^6, which are linearly independent. If a3=0 then the difference from I has square zero. Thus on the elements of the centralizer in G having order dividing three, the coefficient a3 is an injective homomorphism to (F3,+): product cross terms begin at degree six, and the kernel would be forbidden square-zero elements. This subgroup has exactly three elements since it includes <T^3>.

The full polynomial centralizer is abelian, so its intersection with G is an abelian finite 3-group with precisely three elements of order dividing three. It is cyclic by the elementary classification of finite abelian groups (equivalently, the cubing map has kernel of order three, and induction on its image). Its exponent is at most nine, because every 3-power order matrix in GL(7,3) is I+M with M^7=0 and (I+M)^9=I. It contains T of order nine, hence C_G(T)=<T>.

## 3. Self-centralizing elementary abelian subgroups

Let E<=G be elementary abelian of order nine. If g in C_G(E) lies outside E, it is nonidentity and has order three or nine by the preceding exponent bound. In the former case <E,g> is elementary abelian of order 27, excluded by the predecessor theorem. In the latter case E<=C_G(g)=<g>, impossible since a cyclic group of order nine contains only three elements of order dividing three. Therefore C_G(E)=E. Conjugation embeds N_G(E)/E in GL(2,3), whose order is 48 and whose 3-part is three. It follows that |N_G(E)|<=27.

## 4. A normal elementary abelian subgroup of bounded index

In UT(4,3), let U be the kernel of the projection onto the two upper triangular 2-by-2 diagonal blocks (equivalently retain entries (1,2) and (3,4)). Then U consists of
```
[ I2  X ]
[ 0  I2 ],
```
with arbitrary 2-by-2 ternary X. It is elementary abelian of order 81 and normal of index nine. The subgroup E0=P intersect U is normal in P, has order at most nine by the predecessor theorem, and P/E0 embeds in UT(4,3)/U of order nine.

If |E0|<=3 then |P|<=27 immediately. Otherwise |E0|=9, and its corresponding subgroup E in G is normal. Thus G=N_G(E), which has order at most 27 by Section 3. This proves |G| divides 27.

All arguments use exact linear algebra, the preceding cap obstruction, and elementary finite group theory. No computational cutoff is involved. They apply to the whole linear stabilizer in the conditional translation model, not merely to a prescribed host ordering. This is a mathematical proof, not a new Lean checker acceptance. No signed interval reservation or central-control record is changed. The original unrestricted problem remains open.
