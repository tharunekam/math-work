# q=84, D=45: both mixed split-residual rows excluded by quotient parity

Conditional support for W102's regular elementary-abelian ternary translation model of MO 460505. Original construction, ownership, and attribution remain with W102 and earlier contributors. Pinned predecessor Q84-RESIDUAL-PENCIL-SLICE.md at 0cd01a0ce681f997c6b812dfc8b8c46a6c42fc7d and Q84-DEFECT-PENCIL.md at b2e27d0608b52664711d895d76bd7d1b1513e07c. This does not prove or disprove the unrestricted catalog statement.

**Result.** Both symmetric mixed split-residual rows (U=4, Fs=Ft=9, six normal pure singletons of one label, three pure double-deficit charts of the other, three distinct mixed residual charts of weight one) are impossible. Their incidence histogram was (24,6,84,7,0,0,0), ell=0. Five of the seven preceding arithmetic rows remain, i.e. five of the original 164. The reduction is analytic; the finite parity obstruction is computational and independently reproduced.

## 1. Dual slices determine the incidence multiplicities

By Q84-DEFECT-PENCIL.md, write S for the six singletons, A for the three mixed residual points, D for the three pure double-deficit points, and B for the four neither-labelled points. The first three sets consist of four punctured projective lines through the same centre p: two rays form S, one forms A, and one forms D. They exclude p. The primal odd-incidence set O = S union A union B has thirteen points. The six points of S have incidence multiplicity one and the seven points of A union B have multiplicity three.

The fifteen distinct projected planes meet pairwise exactly in a point (ell=0), so their fifteen annihilator lines in the dual PG(4,3) are pairwise disjoint. Their union Y has 60 points and equals the symmetric difference of the hyperplanes H_x orthogonal to x for x in O, by the parity identity in Q84-ALL-TRIPLE-PARITY.md. For every primal projective point x,

    |Y intersect H_x| = 4*v(x)+(15-v(x)) = 15+3*v(x),

because v(x) of the lines lie in H_x and each of the others meets it once; disjointness makes the sum exact. Thus the required slice is 18 on S and 24 on A union B. At p, since p is outside S and A, v(p) is 0, 2 or 3. It equals 3 exactly when p belongs to B. Consequently |Y intersect H_p| is 24 if p is in B, and 15 or 21 otherwise.

## 2. Exhaustive direct census

Normalize p to e0 and the ordered directions of the two S-rays and A-ray in the quotient by p to e1,e2,e1+e2 or e1,e2,e3. These are exhaustive: three distinct projective directions have vector rank two or three; in rank two, rescale the two independent representatives to express the third as their sum, and extend to a basis. The nine points of S union A are d+a*e0 for a in F3 in each of the three directions. The complement has 112 points eligible for B (including p). Enumerate all binom(112,4)=6,210,820 possible B in each normalization. This even relaxes the restriction that B avoid the D-ray.

For each O compute Y by parity of the thirteen orthogonal hyperplanes. Check |Y|=60, the required centre slice, and the nine named ray slices plus the four B slices. Independent C++ (128-bit masks) and JavaScript (four 32-bit words) agree exactly:

| Ambient pencil rank | All B | Size 60 | Centre passes | All named slices pass |
|---|---:|---:|---:|---:|
| 3 | 6210820 | 2615652 | 660474 | 0 |
| 4 | 6210820 | 2049219 | 326592 | 0 |

The full slice histograms also agree. C++ additionally checks the entire incidence histogram after the named filter (no cases reach it). There is no admissible configuration, excluding both symmetric rows.

## 3. A much smaller finite obstruction in the quotient

Write Y0=Y intersect H_p and s=|Y0|. Regard H_p as the projective dual of the four-dimensional quotient. For a direction d of a punctured ray, let K_d be its orthogonal hyperplane in H_p. On H_p all three points of that ray have the same orthogonal restriction K_d, so their parity contribution is just K_d. A point outside H_p annihilates exactly one of the three points of the ray: the equation y(d)+a*y(p)=0 has exactly one solution a. Hence the sum of the three named slices on that ray equals

    3*|Y0 intersect K_d| + 60-s.

This must equal 54 for each S-ray and 72 for the A-ray. It is enough to check these three summed constraints and the centre slice; the 81 points outside H_p need not be enumerated at all.

Each member of B other than p contributes the hyperplane of its direction modulo p. Those directions avoid all three named directions, since all their three noncentre lifts are occupied. Repeated directions cancel in parity. If p is absent, the number of active distinct directions after cancellation is 0, 2 or 4. If p is present, it is 1 or 3, and the centre contributes the full 40-point hyperplane (complementing the parity support).

Normalize the three ordered directions in PG(3,3) as before. Let W be their vector span. If all active B directions are inside W, enumerate the indicated subsets of the other directions in W. Otherwise choose one active direction outside W and send it to the next coordinate axis by an invertible linear map fixing W pointwise (extend a basis of W and a representative of the chosen point). This preserves all three named directions and their hyperplane intersection cardinalities. Enumerate the remaining active directions among the 36 other eligible directions. This is a relaxation and exhaustive orbit cover; it does not require choosing unique representatives of orbits.

The normalized parity-only search in 40-point PG(3,3) gives:

| Ambient pencil rank | Normalized subset cases | Centre passes | All three summed slices pass |
|---|---:|---:|---:|
| 3 | 7809 | 1143 | 0 |
| 4 | 8193 | 1228 | 0 |

Thus only 16002 normalized subset cases are needed, as opposed to 12421640 ambient four-sets. A separate local Python enumeration over all projected multisets, without the outside-direction normalization, also found zero passes among 100492 cases per rank (centre passes 28026 and 20088). The saved quotient script independently checks the smaller normalized census using BigInt masks. The compact obstruction requires only exact finite parity, not the earlier direct census.

## 4. Durable sources and formal verification

- q84_mixed_pencil.cpp: 071efb9ce622d442196fe8d87e2afbbe8769fae4, blob dcabf75e069b983271b6eb035a0df70bfe033d9c, SHA-256 9b0294b161e9953a6e07fd44ae086d638d17c80ce1076907291adcc5969b015b. Locally compiled with g++ -O3 -mpopcnt and executed to exit zero; git hash-object matches remote blob.
- q84_mixed_pencil.mjs: 9644fbbb908459ba01a1f61916e8b12fcb8e966f, blob 7c26b504834830aff2ec05bf632d8edeb7f6cb1e. Independently executed function serialized and committed; immutable readback verified.
- q84_mixed_quotient.mjs: 0b2ed08b77d1de2ddb761830875652493811800a, blob 8184e8ad2ba4e8467356a5e7c732011097fea4fd. Executed normalized quotient function serialized and committed; immutable readback verified.
- Q84MixedQuotient.lean: 06df188f7f800f45403ef7b3b1bf5482f7550b9f, blob 19c0359509aff2ba51f25f3475579c3fa96a61a7. Ordinary kernel decide candidate for exact generated mask equality and both normalized quotient certificates. It is not a formalization of the projective reduction or the translation model. The exact-head hosted workflow is at 954125e25c2431e7a239386c74725fba97d4c99a. No compiler or axiom acceptance claimed until actual native logs.

Independent owner review remains required. No root filing, self-review, change to constructive reservations, or claim of public credit.
