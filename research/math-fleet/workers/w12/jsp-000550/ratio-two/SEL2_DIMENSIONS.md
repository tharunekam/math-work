# Unrestricted two-Selmer dimensions up to one common strict class group

For the two elliptic covers of the coefficient-two problem let K be the unordered-pair field, M its cubic marked-matching field, and F the degree-36 natural/outer compositum. Write c for the dimension of the strict quadratic character group D(M). Class field theory identifies this with the binary rank of the still-unknown projected ordinary S-class group of F. For each twist the unrestricted two-Selmer dimension is
$$
                   \dim_{\mathbb F_2}\operatorname{Sel}_2(E/K)=8+c.
$$
The eight-dimensional part has explicit classes. Twist 7 retains its previous seven matching classes and gains one independent mixed class. Twist 4 retains its five matching classes and gains three. This determines the full finite local contribution. The value of c and the Mordell–Weil ranks remain undetermined.

## Actual local tests

The cubic norm kernel on global squareclasses unramified outside S splits as the 24-dimensional matching part and V=eM(S,2). The prior transfer and rank results give dimension 19+c for V. The preceding projected-unit and transfer packets give nineteen explicit columns in V. Their factors are integral elements of M. Independently of the orbit proof, `verify_norms.gp` re-expresses all 589 factors in the defining cubic over K and checks their relative norms against the squares of the 589 indicated elements of K. For any transfer β one can use the equivalent norm-one representative β³/Norm(β). The equivalence follows because the norm is a square.

There are 19 finite places of K above S, of which two are above 2, eleven above 3, two above 5 and four above 509. They have 44 prime ideals of M above them. At each M prime P we use valuation parity and the quadratic class of the unit remaining after division by the recorded uniformizer raised to that valuation. At odd residue characteristic its residue-square bit suffices. At 2 we use the even-order coordinates of the unit-group logarithm modulo P^(2e+1); Hensel's lemma implies every unit congruent to one at that precision is a square. The four ramification indices are 24, 12, 6 and 3, so the exponents are respectively 49, 25, 13 and 7. All residue degrees at 2 equal one.

For each local place v of K, the retained exact abscissas on each twist have a square right-hand side in K_v. Their X minus cubic-root Kummer coordinates span a space of dimension the number of M-primes above v minus one, plus [K_v:Q_2] at 2. This is the whole local image by the local elliptic-group dimension formula. The check replays all these witnesses. The same local unit-group coordinates are used for the 24 old columns and the nineteen newly transferred ones. The dyadic generator routine is seeded per M-prime in both scripts. At each of the three real K places, positivity at the smallest cubic root is the exact real norm-kernel condition. The nineteen new columns contribute zero signs since their factors are totally positive. At every remaining prime the elliptic curve has good odd reduction. The Kummer image there is unramified, so the outside-S even valuations already suffice.

The binary intersections on all 43 columns have codimension 35 for both twists. Write a pair of integers [m,u] for one matching mask in its established ordering and one projected-unit mask using the nineteen kernel vectors of the preceding packet, with bit zero first.

| Twist | Existing matching dimension | Additional independent [m,u] |
|---|---:|---|
| 4 | 5 | [3178520,327922], [9208096,296445], [295424,218454] |
| 7 | 7 | [13860996,512171] |

The intersection with the nineteen-column unit subspace alone is zero for both. `twist7_extra.json` gives the 281 factors and 8 matching indices for the new twist-7 class and its actual local bits in all 19 K completions. Each K/M prime identifier is one-based in PARI's order. Field factor indices are zero-based. Each local component packs the valuation parity into bit zero and the remaining unit characters above it. The verifier independently decodes every field and local product from the two masks.

## Why the unseen component contributes exactly c

By definition D(M) consists of the everywhere-unramified quadratic characters split at the real places and all finite primes above S. In the outside-S even-valuation squareclass space, it is the precise kernel of localization at S and at infinity. At odd places outside S, even valuation already means unramified. All of D(M) lies in V by the earlier transfer, the odd S-class groups of the easy fields, and the pair norm. Its dimension is c. Consequently the image of V under strict localization has dimension 19. The nineteen known S-unit columns have localization rank 19 by direct binary elimination across the 44 finite M places. Their span therefore maps isomorphically onto the full local image and
$$
                        V=U\oplus D(M).
$$
All elements of D(M) pass the elliptic local conditions, including the unramified conditions at good odd places. Thus the two measured lists, enlarged by this same strict summand, give the asserted unrestricted dimensions. At another good place strict characters can have nontrivial unramified Frobenius; this calculation by itself only identifies their common zero restrictions at S and at infinity.

## Reproduction

Use PARI/GP 2.17.2 from this directory. Run `gp -fq -s 245M local_bits.gp` and retain the lines beginning with `UNITPLACE `; removing that prefix gives `unit_local.jsonl` up to JSON whitespace. Run `gp -fq -s 450M elliptic_places.gp`. The `PLACE ` and `REAL CONSTRAINT ` lines, with the prefix removed, give `elliptic_places.jsonl` and `real_rows.jsonl`. Run `gp -fq -s 175M verify_norms.gp` and verify the final count of 589. Finally, `python verify_local.py` reproduces `local_result.json`. The real elliptic witness and the prime fields, cubic maps, and valuation conventions are also bound to the primary matching and projected-transfer packets.
