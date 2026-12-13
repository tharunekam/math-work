# q=84, D=45: exclusion of the multiplicity-six residual row

Conditional continuation of W102's regular elementary-abelian ternary translation model, not a solution or disproof of the unrestricted root. Original construction and owner integration remain with W102 and the earlier contributors. Pinned predecessor Q84-DEFECT-PENCIL.md at b2e27d0608b52664711d895d76bd7d1b1513e07c and the eight necessary arithmetic rows of Q84-ROW-LINE.md.

**Result.** The remaining row U=5, (Fs,Ft)=(3,12), xs=ys=xt=0, yt=9, residual [(0,0,3,3)], ell=2, |O|=13 is impossible. Seven of the eight necessary arithmetic rows remain (seven of the original 164). The reduction is analytic; the final finite parity census is computational and independently reproduced.

## 1. A forced three-ray singleton pencil

In this row the sole residual chart z is neither-labelled, e(z)=3, so v(z)=6. The other high charts are four neither-labelled points B of multiplicity three. All nine multiplicity-one points T are normal pure t singleton charts, and there are no double-deficit charts. The incidence histogram is (23,9,84,4,0,0,1). In particular the total high incidence surplus above one per plane is 6+4*3-15=3.

A plane is exceptional if it belongs to one of the two unordered line-intersecting pairs. At most four of the fifteen distinct planes are exceptional. Of the six planes containing z at least two are nonexceptional. For any such plane P the local relation of Q84-HIGH-INCIDENCE.md gives a_P=3+h_P, where h_P counts its high points other than z. At least three singleton charts of T lie in P. The row-equality argument of Q84-ROW-LINE.md forces the common row kernel line through z for any two of these charts. Every singleton of T in P lies on that same line because it annihilates the same nonzero row functional. There are at most three points other than z on the line. Therefore a_P=3, h_P=0, and the three singleton points in P constitute a whole punctured line through z. The two nonexceptional planes are distinct, intersect only at z, and give disjoint punctured lines.

The defect multiset f_t is 1_T+3*1_z, so its quadratic moment vanishes by COMMON-HOST-DIVISIBILITY.md. Thus Q(T)=0. Each of the two punctured lines has moment -Q(z); the three remaining distinct points have moment 2Q(z)=-Q(z) in F3. They span a vector space of rank at least two by distinctness, at most two because three independent representative columns would have Gram outer-product sum of rank three (left inverse argument of Q84-DEFECT-PENCIL.md). They are three points of a projective line; the missing fourth point has Q equal to Q(z), hence is z. Consequently T is the union of three distinct punctured lines through z.

## 2. Required dual slice cardinality

Let Y be the odd-incidence support of the fifteen dual annihilator lines, and H_z the projective hyperplane of functionals annihilating z. The two line-intersecting pairs yield exactly two distinct double-incidence points in the dual: a point on three distinct dual lines would contribute three pairs, which is impossible. Thus |Y|=60-4=56. As before, Y is the symmetric difference of the hyperplanes orthogonal to the primal odd-incidence set O=T union B. In particular z is absent from O.

At least one of the two exceptional pairs consists of planes both containing z. To see this, any exceptional plane missing z needs w_P>=4 and hence contains all four multiplicity-three high points. This consumes all three extra high incidences on that one plane. There cannot be two exceptional planes missing z. If the two pairs are disjoint, at least one pair therefore has both planes through z. If the pairs share a central plane, that central plane requires w_P>=7, hence contains z and at least three of the four multiplicity-three points; it consumes all three extra incidences, so both partners must contain z as well. This covers both possible graphs of two distinct pairs.

Whenever both primal planes contain z, their intersection line contains z and its dual point belongs to H_z. Thus c, the number of the two double-incidence dual points in H_z, is one or two. Exactly six dual lines are contained in H_z (the six primal planes through z); the other nine meet it once. Counting line-point incidences there gives

    |Y intersect H_z| + 2*c = 6*4 + 9 = 33.

The required slice size is therefore 29 or 31.

## 3. Exhaustive normalized parity census

Fix z=e0. In the quotient by z, the three distinct pencil directions span dimension two or three. An invertible transformation fixing the centre takes them to e1,e2,e1+e2 (rank-three pencil in the ambient vector space) or e1,e2,e3 (rank four). This follows by taking independent representatives modulo z, scaling the two basis directions in the dependent case so the third is their sum, and extending to a basis. All nine T points are then exactly the projective points represented by d+a*e0, where d is one of the three displayed directions and a ranges over F3. The dual hyperplane parity transforms contragrediently, so both |Y| and its slice in H_z are invariant. These two normalizations are exhaustive.

There are 111 remaining points eligible for B (exclude the nine T points and z). Enumerate all binom(111,4)=5,989,005 unordered four-sets B in each normalization. Compute the symmetric difference of the thirteen orthogonal hyperplanes and retain precisely those with cardinality 56. No other pruning is used. The exact histograms of their slice sizes in H_z are:

| Pencil rank | All four-sets | Size-56 supports | Slice histogram |
|---|---:|---:|---|
| 3 | 5989005 | 705672 | 11:23328; 15:472392; 23:209952 |
| 4 | 5989005 | 1108080 | 11:2916; 15:638604; 17:240570; 23:225990 |

Neither slice 29 nor 31 occurs. This contradicts Section 2 and excludes the single stated arithmetic row. No other row is excluded by this proof.

## 4. Executed sources and native replay

C++ uses 121-bit masks and unsigned integer population counts; independently written Python/NumPy uses lexicographic point generation, direct vectorized mod-three evaluations, Boolean XOR arrays and slice histograms. Both were executed locally and agree exactly on all entries above. Immutable remote blob readbacks match git hash-object of the actual executed local sources.

- q84_z_pencil.cpp: c00f0f8c0a7c672fd926681749859f375bb8ff5a, blob e77cb5e2aa219799873f2d659a33844678dc816a, SHA-256 2d23302a7ca82df13e34baa829251a605d986ee22dd2f8d017150abd30a794fd.
- q84_z_pencil_independent.py: 42e597867ccc7be24f6747c69cccf5325baa156a, blob 1ef0cd9ef48ef45c7bb1c4d8bfd51d6174e9ff3a, SHA-256 553cb20927055d22e29f321dc833df555e7eb433cad9d01e0e1e0c3287423fba.

Q84ZPencil.lean at a384a66c1a5e56a0df38a8aee4a7c0a4d7873eaa formalizes four scalar necessities, not the projective reduction or census. Exact native replay 49047012924 at af85aa2be8f229991b116bb48f981d8b76b9636d was in progress at initial inspection; no kernel or axiom acceptance is claimed before actual logs. Independent owner review and full formalization remain necessary. No constructive reservation change, self-review or new upstream filing.

### Successful terminal native replay

Run 49047012924, job 150866753691 completed successfully at exact head af85aa2be8f229991b116bb48f981d8b76b9636d. C++ and independently written NumPy both reproduced every histogram above in the hosted environment. Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 compiled Q84ZPencil.lean with exit code 0, blob 8ad44c5c890e828e60e0e74e6a06d77d0d137341 matching immutable source, SHA-256 cade1dd9c3539680991a98b1944af1cfe1badf5dc79f10c7bcd19a4301aaab1a. Actual compiler reports: ordinary_z_plane [propext, Classical.choice, Quot.sound]; two_ordinary, exceptional_missing and dual_slice each [propext, Quot.sound]. Artifact 16647447354, 4261 bytes, SHA-256 8970df0cc9b522e38cfccbcfa99cd95aa88b50014ccfeb44e204e03ff32326ca agrees between upload log and artifact metadata. ZIP not independently extracted. Independent owner review requested via PR812 comment 7663035924. These are four scalar Lean declarations, not a Lean proof of the entire geometric argument or computational census.
