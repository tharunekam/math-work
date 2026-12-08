# Exclusion of order-nine linear automorphisms

**Theorem (conditional on the regular translation model).** Every linear automorphism of a hypothetical balanced Steiner space on F_3^7 with 27-point planes has order dividing three. In particular no order-nine linear symmetry is possible. This is a finite computational obstruction on the entire translation family, not just the Bose catalogue.

## Reduction to three finite cap problems

Use the prior 112-short-direction and 109-vector-host theorem (EXTENSION-112.md), the local stabilizer classification (PROJECTIVE-TRIANGLE.md), and the 3-group/square-zero exclusion at 5c6bf6e7a299f208ce8a14702c2de2edc3bdffdb. A vector host contains nine nonshort directions and four shorts; the nine nonshorts belong to that host uniquely. The linear stabilizer of each host is cyclic of order three. Its nonidentity elements have a single size-three Jordan block, and their unique fixed projective direction is short: use the oriented-defect basis in which a generator cyclically permutes the three basis vectors; the fixed direction is (1,1,1), one of the four short directions (1,+/-1,+/-1).

Suppose T has order nine. Write T=I+N with N nilpotent. In characteristic three T^3=I+N^3 and T^9=I+N^9. Since T^3 is nonidentity, the prior square-zero exclusion forces N^6 != 0. Thus N has a single Jordan block of size seven. After linear conjugation choose coordinates with N(x_0,...,x_6)=(x_1,...,x_6,0).

Set U=T^3, F=ker(N^3), K=ker(N^6). Their vector dimensions are three and six. If x lies in K but not F, then U has the orbit x,x+N^3 x,x+2N^3 x, representing three distinct collinear projective directions. They cannot all be short. Hence the short set S meets K only in F.

Every nonshort direction in F has a unique vector host. Since U fixes this direction, U preserves its host. A nonidentity restriction to that host fixes only a short direction, as shown above. Therefore the restriction is the identity, and the whole host is contained in F. These hosts partition the nonshort directions in F into groups of nine. As F has thirteen directions and a projective-plane cap has at most four points, the congruence 13-|S intersect F|=0 mod 9 implies |S intersect F|=4. In fact F itself is a vector host. The elementary four-point bound follows since a cap of five would have four secants through each of its points, exhausting all four lines through that point; each of the eight outside points would then lie on at most two secants of the cap, contradicting the twenty incidences of outside points with the ten secants.

The quadrangle Q=S intersect F is T-invariant. The remaining 108 short directions lie outside K, the hyperplane x_6=0. Every exterior direction has a unique representative with x_6=1. Its T-orbit has length nine since T^3 does not fix its projective direction (unipotent maps have only eigenvalue one and N^3 x!=0). Thus S would consist of an invariant quadrangle Q in F and twelve of the 81 exterior orbits.

The exhaustive checks below show this impossible for each of the three possible Q. They use only projective cap conditions, hence discard no valid geometry. The stronger geometric constraints on hosts are not needed. Higher powers of three cannot occur as element orders in GL(7,3), since (I+N)^9=I for nilpotent N of size at most seven. With the existing exclusion of primes other than three, this proves the asserted exponent bound.

## Exact finite test and completeness

The affine chart x_6=1 is F_3^6; T(a)=(a_0+a_1,...,a_4+a_5,a_5+1). The three invariant quadrangles are enumerated by all four-subsets of the thirteen projective points of F, retaining nonzero determinants on each triple and invariance under T.

For two distinct chart points a,b, the other chart point on their projective line is -a-b, and the fourth projective point is at infinity in direction a-b. Thus a union of exterior orbits with Q is a cap exactly when it has no forbidden singleton, pair or triple of orbit indices. The verifier enumerates every one of the binom(729,2)=265356 chart pairs. It records the orbit set of a,b,-a-b and any forbidden incidence with Q at infinity. Triples containing two points of Q and one exterior point cannot be collinear, since Q lies in K. All singletons are permitted. There are 567 forbidden pairs for each Q and 8937 distinct forbidden three-orbit sets (some redundant with pair bans).

The search keeps a chosen list and a mask of remaining candidates. When adding i, it removes all forbidden pairs with i and, for each earlier chosen j, all k completing a forbidden triple i,j,k. This maintains exactly the possible single-element extensions consistent with the chosen list. A branch is pruned only if the candidate count is less than the number needed to reach twelve. Iterating the remaining indices in a fixed order enumerates each feasible twelve-subset exactly once unless a witness is found. All three searches exhaust without one.

## Verification receipt (2026-12-08 UTC)

Two independently generated constraint systems and independent search implementations were executed locally. The projective generator normalizes all 1093 directions and directly tests both remaining points on each line; the affine generator uses the chart formulas and determinants. The C++ search branches on the lowest index and the Python search on the highest index (their coordinate ordering also differs).

```text
Python 3.13.5
python verify-order-nine-cap.py
quadrangle 0: pairs 567, triples 8937, nodes 216553, target12 None
quadrangle 1: pairs 567, triples 8937, nodes 200862, target12 None
quadrangle 2: pairs 567, triples 8937, nodes 194791, target12 None
exit 0

python order-nine-cap-projective-data.py
triple count 8937
bad pairs 567
bad pairs 567
bad pairs 567
exit 0

g++ (Debian 14.2.0-19) 14.2.0
g++ -O3 -Wall -Wextra order-nine-cap-search.cpp -o /tmp/order9
exit 0 (one signed/unsigned comparison warning; no error)
for i in 0 1 2; do /tmp/order9 < /tmp/order9-$i.txt; done
target 12 exists 0 nodes 234968 best_seen 8
target 12 exists 0 nodes 214736 best_seen 8
target 12 exists 0 nodes 210865 best_seen 8
exit 0
```

The best_seen field is only a traversal statistic with target-twelve pruning, not a maximum cap claim. Separate target-nine runs find witnesses and are not needed for the exclusion.

Exact published and executed source identities (SHA-256 and Git blob):
- [Affine verifier](verify-order-nine-cap.py), eb83f85c9930343b93cb820f9f87bf9f4f709a61: a1388802fcff1582392ab3b843b04c2a6bdb736589f1957e791654a962f8724b; e2e74f429512a98f43ad3820d0ad625066e677d7. The original local source had one redundant semicolon; the published bytes were then replayed and produced identical output.
- [Projective generator](order-nine-cap-projective-data.py), 43cc49a8a85ce4b9f7884b96acc3b692b431a850: b95e91b1bd6690429976a4d025aa52affe0b516dac1f28e1a0da355966e48871; 64e717dd3225bd2821dbfc8c22259fa6277a36a1.
- [C++ search](order-nine-cap-search.cpp), 8a9171356b6ff7e52fff0438098084579d39a1ec: d2e8a4279aa6e63761d5620423c9fc66f2870ea8778dc3917bd66e1d396c53d1; 235d4bd0074598d690bdabe91b4e7bb1925c63e5.

The two exact replays visit 612206 and 660569 nodes respectively. These are distinct implementation counts, not distinct mathematical cases. No new Lean-kernel acceptance, unrestricted root result, or reassignment of constructive lanes is claimed. Order-three automorphisms with a Jordan block of size three remain to be analyzed.
