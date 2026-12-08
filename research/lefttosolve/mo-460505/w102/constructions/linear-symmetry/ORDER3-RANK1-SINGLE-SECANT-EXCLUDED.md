# Order-three symmetry, quotient rank one: exact local classification and single-secant exclusion

## Scope

The preceding ABELIAN9-RANK2-COMPLETE-EXCLUDED.md (7be141dfba28c598bfd13e72fae02ceace81e9b3) restricts the conditional ternary translation model's linear stabilizer to order 1 or 3. This note begins the remaining order-three case. If its Jordan type is (3,2,2), the unique direction of im(T-I)^2 cannot be a nonshort point on just one secant of the four-short quadrangle of the fixed host. The other two fixed-direction types, and Jordan type (3,3,1), remain open.

## 1. Coordinates and local cap domains

Write H=ker(T-I), the mandatory fixed vector host. For Jordan type (3,2,2) choose coordinates (u,k,t) in F3^3 x F3^3 x F3, with H given by k=t=0, and h0=(1,0,0) in H. The two nonidentity powers and the identity are
    T_a(u,k,t)=(u+a k-a^2 t h0,k+a t h0,t), a in F3.
Indeed T_1-I has square (t h0,0,0), rank four and cube zero, so has exactly this Jordan type. Every exterior short has t nonzero, as a nonfixed short with t=0 would have a collinear orbit. Normalize t=1. Write k=(alpha,p), p in F3^2. A short orbit is described by a label (f,w), with f in F3, w in F3^2, and a fixed p. Its physical points as alpha ranges over F3 are
    (u,k,t)=((f-alpha^2,w+alpha p),(alpha,p),1).
There are nine p cells, 27 orbit labels per p, and a required total of 36 selected exterior orbits (108 short directions).

Within a cell p, two distinct labels with the same w and different f cannot both occur. In fact if y=x+c h0 with c nonzero then the three short representatives Tx,T^2x,y sum to (1+c)h0; interchanging x and y if necessary gives sum zero with distinct k coordinates. For any three distinct selected w values on an affine line, the three labels must satisfy f1+f2+f3=1 in F3: choose alpha1=alpha2=alpha3 for one possible collinear triple, and all three alpha values distinct for another. Their respective u1 sums vanish when the f sum is 0 or 2, and their u_perp sum vanishes because w1+w2+w3=0 and alpha1+alpha2+alpha3=0. These are exactly the possible alpha patterns with zero sum. The additional local cap restriction is that the difference of any two labels (f,w) must not lie on a short H direction. This is necessary and sufficient to avoid a triple consisting of two exterior shorts in the cell and one H short: equal k coordinates force equal alpha, and the difference then equals the difference of their labels. Two exterior points in different p cells cannot differ by an H vector.

Thus for every H quadrangle the local domain is finite: assign absent,0,1,2 independently to each of nine w cells, enforce the twelve affine-line sum constraints on the full triples, and reject the forbidden H differences.

An exhaustive Python enumeration of all 4^9 assignments for each of the 234 H quadrangles, and an independent JavaScript enumeration of direct physical short-pair and short-triple conflicts, agree exactly on every quadrangle's local counts. Here the three types of h0 mean a short point, a nonshort point on two secants, or a nonshort point on one secant of the quadrangle:
| h0 type | number of H quadrangles | local choices of sizes 0,1,2,3,4,5 |
|---|---:|---|
| short | 72 | 1,27,243,837,945,81 |
| double secant | 54 | 1,27,216,486,324,27 |
| single secant | 108 | 1,27,216,567,432,0 |

No local size 6 or more is possible. In particular, in the single-secant type every one of the nine p cells must have exactly four labels, because 36 exterior orbits are required.

## 2. Single-secant normal form and anchor normalization

All H quadrangles with a specified single-secant direction h0 are equivalent under a projective transformation fixing h0. A projective quadrangle in PG(2,3) is a frame, so its unordered stabilizer contains every permutation of its four points. This group acts transitively on the six single-secant nonshort points: a pair of quadrangle points determines two nonshort points, one of which is the intersection with the opposite secant and the other is the unique single-secant point. The six pairs are transitively permuted. The frame correspondence and this transitivity give the desired map. Its linear representative A may be multiplied by -1 to fix the vector h0, and (u,k,t)->(Au,Ak,t) then commutes with T_a. We therefore choose the fixed H quadrangle with ternary vector encodings 13,22,7,25 (coordinates f+3wx+9wy); h0 is 1. This is a cap and h0 lies on exactly one of its six secants.

The shears u -> u+U(p,t), where U is any F3-linear map of the last two coordinates p of k and t into H, commute with T_a and fix H. Every p cell has four labels, so choose a label in each of p=(0,0),(1,0),(0,1). These are affinely independent. A shear sends all three selected labels to zero. Each anchor cell's domain becomes the 64 local four-sets containing zero, without imposing a restriction on the unknown solution.

## 3. Exact cross-cell relations

For three distinct collinear p cells p1,p2,p3 with p1+p2+p3=0, a collinear triple of physical points must have alpha1+alpha2+alpha3=0. Hence either all alpha are equal or they are pairwise distinct. For equal alpha, the u sums vanish exactly when the f sum and the w sum both vanish. For pairwise distinct alpha, the sum of alpha squares is 2, and the possible sums alpha1*p1+alpha2*p2+alpha3*p3 are precisely the two opposite nonzero vectors in the common line direction. The second forbidden condition is therefore f sum =2 and w sum = plus or minus (p2-p1). These tests depend only on the projective line direction, and are symmetric under reordering the three cells. Conversely any collinear triple across distinct cells must occur in one of these tests. Together with the local tests, they give all necessary exterior cap conditions.

Enumerate the 432 local four-sets once. For each of the four line directions (ternary encodings 1,3,4,7), the independent C++ and JavaScript implementations build the ternary compatibility relation on ordered triples of local four-sets. The C++ implementation uses the two analytic tests; the JavaScript implementation computes the actual physical third point for all 9 choices of two orbit parameters and converts it back to its orbit label. Both produce these exact numbers of allowed ordered triples:
    2,866,428; 2,881,008; 2,869,344; 2,866,428.

## 4. Complete normalized contradiction

There are twelve affine lines on the nine p cells. Initialize each anchor domain to its 64 sets and each other domain to the full 432 sets. On a line with one singleton domain, use the exact ternary relation to retain only values in the other two domains that have a compatible partner in the other domain. This propagation cannot remove an assignment belonging to a valid global cap. Repeat until no domains change or a domain becomes empty.

The C++ implementation uses smallest-domain branching, with this propagation, and visits 34,065 nodes: 1,64,1,568,32,432 at depths 0,1,2,3. No node reaches depth 4. No deferred cases or positive cap are found. Independent JavaScript fixes the order of the three anchor assignments, applies the same necessary support test with a separate bitset representation and direct physical relations, and visits 1,64,1,568,34,880 at the four depths. Exactly 1,56,1,232,0 survive propagation at these depths. In particular all complete anchor choices contradict a mandatory line, and no further branch is needed. Different node counts reflect different propagation and branching orders; the exact local domains and all four full ternary relation counts agree.

This proves that no 112-short cap, even before considering the vector host partition, is compatible with the single-secant rank-one order-three normal form.

## 5. Reproducibility

Published independent sources and receipts:
- order3_rank1_local.js: cb64b061ec69ad067198fc131064c9df253adffc, blob 02922b0207e4e1d10e9bf2495efa299ad5660286 (exact read-back); full local receipt 45ee54bf6419b13c4717f4df3ea04fcf306cd239.
- order3_rank1_single_secant.js: 98ae181597219a75b7d96cebe61d70eaefc5fb54, blob 0afd372f5e50c4d8fdd8d0939b5bc7a8cdd67f3f (exact read-back); full single-secant receipt 6e1b810ee33c47a802687aa9f8002bfd4dd2364a.
- Run node order3_rank1_local.js and node order3_rank1_single_secant.js. Separate Python and C++ implementations and complete execution logs are preserved locally.

The short and double-secant types can have five-orbit cells and are not excluded here. The quotient rank-two Jordan type (3,3,1) is also open, as is the trivial stabilizer and the unrestricted MO 460505 statement. No hosted range changes, Lean checker result or upstream submission is claimed.
