# The residual elementary-nine (0,0) cap has no host partition

Conditional theorem for the regular ternary translation geometry (2187,3,27). This excludes the last rank-two-quotient normal form of an elementary abelian order-nine pointwise stabilizer of a vector host. It does **not** settle MO 460505, which allows arbitrary finite linear spaces.

Inputs: ../RANK-TWO-QUOTIENT-NORMAL-FORMS.md, CHART-PROFILE-AND-GAMMA-ONE-OBSTRUCTION.md (ae12d143b33476018b0ca80ec0020879a5fec05f), ../../EXTENSION-112.md. The previous chart theorem gives counts 4422 or 2244 for the twelve exterior short orbits, and a nonempty subset of the corresponding large quadratic-character class on J. Multiplication of (h,u,t) by a nonsquare field scalar centralizes the residual action and interchanges these two chart-count profiles. Thus use 4422 with charts t=1,i,1+i,1-i. In this normalization J-shorts are among the two axis directions in F9. We need no assumptions on W_J, on weights, on the host orbit sizes, or on the surviving Bose specimens.

## Exact cap census

Use F9=F3[i], i^2=-1, and coordinates (h,r,u,t). The short orbit with label (c,d) in chart t consists of (c-u^2/t,d,u,t) for u in F9. Four shorts Q form a quadrangle in the fixed host H. The 54 possible Q have a nonempty subset of the two allowed J directions (36 with one J short, 18 with two). 

Here are exact cap constraints, derived independently of enumerating projective lines.

* In one chart, two labels with equal r value are forbidden when their nonzero c-difference has character chi(t). A pair is also forbidden whenever its label difference, viewed as (h,r) in H, is in Q. This is because two projective points with t and u equal have difference in H.
* Three distinct labels in the same chart can give a collinear triple exactly when their d-sum is zero and their c-sum is zero or has character chi(t). The identity for u1+u2+u3=0 is sum u_j^2=-(u1-u2)^2. The pair test handles two labels equal; all three equal only gives coincident points, not a collinear triple.
* For three distinct projective t directions choose signs e_j in {1,-1} so sum e_j t_j=0. Write a=e_1 t_1, b=e_2 t_2. With signed u-coordinates U1,U2,U3 summing to zero, the required signed sum of c labels is
      U1^2/a + U2^2/b -(U1+U2)^2/(a+b)
      = (b U1-a U2)^2/[a b (a+b)].
  It ranges over zero and the nonzero values of quadratic character chi(a b (a+b)). Thus, with signed d-sum zero, those and only those c-sums are forbidden.

Two labels in the same chart and one in a different chart cannot be collinear, because the t directions would be linearly independent. A line with two points in H is contained in H. These tests cover every possible collinear triple.

The centralizing coordinate change (h,r,u,t) -> (h+L(t),r+ell(t),u,t), for F3-linear L and ell, fixes H pointwise. Its values at 1 and i are arbitrary; so normalize one chosen label in each large chart to (0,0). Enumerate each possible four-label subset in the two large charts and each possible two-label subset in the remaining charts; apply the local and cross-chart tests above. There are 186,624 anchored assignments, exactly 93,312 with one J short and 93,312 with two. The 16 choices of anchors give 16 distinct representations in each shift orbit: a four-set cannot have a nontrivial translation stabilizer, since its orbits would have size three. Take the least tuple of four 27-bit masks under these 16 choices. Exactly 11,664 canonical caps remain, with no symmetry assumption beyond the justified shifts.

A first implementation generates the forbidden triples by expanding all 985 eligible projective points and looking up the other points on their secant lines. It obtains the identical 186,624 anchored assignments, identical 11,664 canonical records, and a 450-entry cell-count histogram. The independent self-contained checker H-only.cpp uses the displayed field identities instead of those projective-line clauses.

## Fixed-host obstruction, with no assumption that other hosts are invariant

Let p be any exterior nonshort direction. If it is in a vector host U, then U has four short directions and U differs from H. Two different hosts intersect in vector dimension at most one, and their intersection, if a projective point, is short because each nonshort direction belongs to exactly one host. A four-short U through p has two shorts a,b such that p,a,b are independent: otherwise all four shorts would lie on a single projective line through p, contrary to the cap bound. Thus all possible hosts through p are among span(p,a,b) for the 6,216 unordered pairs of the 112 shorts.

For every canonical cap, test the 23 nonshort exterior orbit labels of the first large chart, taking the u=0 representative of each. Reconstruct every independent span(p,a,b) explicitly as the thirteen projective directions: p plus q, q+p, q-p for the four projective directions q in span(a,b). If the span has exactly four shorts, require that it meet H in at most one projective point and that such a point be short. These tests are necessary regardless of whether U itself is stabilized by any element of K, or whether the host partition is K-invariant.

The self-contained exact checker finds **exactly two uncovered labels for every one of the 11,664 caps**. It can stop the search for a covered label at the first compatible span, but completely exhausts every pair for every uncovered label. It uses no floating-point computation, external solver, heuristic cutoff or input certificate. Since every nonshort point must be hosted, none of these caps can extend to the required geometry. This eliminates (0,0) in its entirety, including every W_J=6 profile and the previously considered W_J=15 cases.

A separate exhaustive RREF enumeration generated all 925,771 three-spaces, then tested the intersections of each candidate with its nine group translates. There were 95,886 eligible canonical orbit rows before cap membership, of which 144 have size three and 95,742 have size nine. It found exactly six uncovered exterior orbit labels in every canonical cap (two in each large chart and one in each small chart). Independent point-centred replay of all six stated holes per cap tested 435,020,544 pairs, 434,950,560 independent spans, and 19,245,600 four-short spans. All of these latter spans failed before any translate test: 933,120 meet H in more than one projective point, and 18,312,480 meet H in a nonshort point. The first-chart self-contained verifier therefore captures the stronger obstruction already at the fixed-host level.

## Reproduction and receipt

Self-contained source: H-only.cpp, commit 953bca89c7a7eff46c03693542a1a2ad1d345ce4. The fetched Git blob 145505da5c2e08e7e2c80bdd09677884df0cf5a4 matches the exact executed local bytes. SHA-256 11af316f54b2f956f6d570a7317d52cdb6c9c1c72b4e5723ac6b6f5ebd0857c1.

    g++ -O3 -march=native -std=c++17 H-only.cpp -o H-only
    ./H-only

Compiler g++ (Debian 14.2.0-19) 14.2.0. Exit zero. Exact stdout:
    independent cap census: Q=54 anchored=186624 canonical=11664
    H-only replay: caps=11664 pairs=159264104 spans=159115244 four-short spans=7707336 H dimension conflicts=1397112 H nonshort conflicts=6065280
    HOLES 2 11664

The independent cap and RREF host-orbit census and its separate six-hole point-centred replay were also executed locally, exit zero. Their source hashes are respectively f30e45793f5749c878976af7a2e6be388d54ce67499e49e304a551a334f8e636, fb649e6656b5fe149dc0e9086aa3c917e1939875228067fded7211e4f26c1498 and 241cd22114ba1c6c74751c1099aee4d09665a688db94e68f6644845cee7c7803. Canonical cap manifest SHA-256 68ae1eed0137d28dde28c04d5289af2e1ef196005ccd74be95d27f4f404f2098, six-hole manifest 79ad0252ccc4944b8e69f9b631b9e6b0171386d799746ff1d61dc5ab9d510a8a. The first-chart certificate generated by the self-contained verifier has SHA-256 30046ea28e36ff79c3a3d42b207b075bb85f5d4c38b61c8078cc3432de7b23e0.

Together with the previous exclusions of the other three normal forms and the common-quotient-kernel dimension-three case, no order-nine pointwise stabilizer of a vector host is possible. The order of the pointwise stabilizer is now at most three, and since its quotient in the ambient linear symmetry group has order at most three, the ambient linear group has order dividing nine. This does not assert the elimination of order-nine groups with a nontrivial action on the invariant host. No Lean-kernel verdict, unrestricted root proof, or change of construction reservation is claimed.
