# All rational origins in six further four-input split isogeny classes

Each source triple below is the unique primitive positive model in its rational isogeny class with more than one positive integral input. All six attain exactly four. The table gives every other primitive model in those classes that attains even one. In particular (1,12,809101) is the unique primitive positive model with any positive input on its class. Across the six classes there are sixteen models and thirty-four marks.

| Isogeny class of | Primitive coefficients | Origin | All positive inputs and square roots |
|---|---|---:|---|
| (1,11,9890) | (1,11,9890) | 108790 | 10 → 10989, 48 → 110929, 168 → 720551, 898 → 8881221 |
| (1,11,9890) | (111,341,430) | 146630 | 6 → 59363 |
| (1,11,9890) | (89,319,430) | 137170 | 8 → 79143 |
| (1,11,9890) | (89,899,9890) | 8891110/81 | 10 → 890109 |
| (1,14,11999) | (1,14,11999) | 167986 | 1 → 600, 6 → 6545, 856 → 10271145, 10081 → 414872880 |
| (1,14,11999) | (141,1714,11999) | 20566286/121 | 6 → 791945 |
| (1,14,11999) | (799,5999,11999) | 71982001/400 | 1 → 240000 |
| (1,15,1162) | (1,15,1162) | 17430 | 2 → 465, 24 → 15865, 846 → 3250709, 1520 → 7826481 |
| (1,15,1162) | (31,129,166) | 21414 | 2 → 2331 |
| (1,15,1162) | (37,387,1162) | 449694/25 | 2 → 11625 |
| (7,8,28799) | (3199,3599,28799) | 103647601/400 | 1 → 576000 |
| (7,8,28799) | (457,488,929) | 453352 | 4 → 115227 |
| (7,8,28799) | (7,8,28799) | 230392 | 1 → 1440, 120 → 1671241, 514 → 14802687, 107880 → 44998150439 |
| (1,12,809101) | (1,12,809101) | 9709212 | 14 → 169455, 17404 → 7154497235, 67424 → 54552825825, 66868244 → 1703812787054235 |
| (3,7,236134) | (2539,3871,6382) | 24704722/9 | 8 → 5667327 |
| (3,7,236134) | (3,7,236134) | 1652938 | 9 → 61712, 2760 → 322916321, 11244 → 2655090697, 33393360 → 429713592788479 |

The source marks already occur in the 457-model record list. These results close the full rational group, all split isogeny vertices and all rational origins with unbounded input. For coefficients with common gcd k the corresponding primitive table mark is k times the original input. [Source models](../../pell-secant-orbits/source-models.json)

## The six full Mordell–Weil groups

For source coefficients A,B,C write p=C(B−A), q=B(C−A). The map X=BC(1+Ax), Y=ABCy gives Y²=X(X−p)(X−q). In every row the positive root differences are coprime. The free bases and good Frobenius test primes are as follows.

| Source | p, q | Three generators (X,Y) | Test prime |
|---|---|---|---:|
| (1,11,9890) | 98900, 108779 | (73370,8144070), (108790,108790), (1196690,1195493310) | 47 |
| (1,14,11999) | 155987, 167972 | (167986,167986), (25844,21864024), (335972,100791600) | 11 |
| (1,15,1162) | 16268, 17415 | (12642,467754), (52290,8104950), (17430,17430) | 11 |
| (7,8,28799) | 28799, 230336 | (14632,6686824), (230392,1612744), (1843136,2322351360) | 5 |
| (1,12,809101) | 8900111, 9709200 | (9709212,9709212), (145638180,1645274519460), (168988834860,69464530408028820) | 7 |
| (3,7,236134) | 944536, 1652917 | (568764,481363932), (1652938,4958814), (46282264,306018329568) | 5 |

Split two-descent at infinity and every prime dividing 2pq(q−p) gives rank upper bound three in each case. The three listed generators together with the branches 0,p span 32 global Kummer classes, proving rank three and saturation at two. Good residue point counts have gcd four, so rational torsion consists of the branches and the identity. The endpoint products pq and q(q−p) are nonsquares, while the middle product is negative. Each immediate two-neighbor is nonsplit and has only its dual rational two-edge. If an odd-prime isogeny ℓ existed, two distinct rational two-directions on opposite sides would compose with it to give rational cyclic degree 4ℓ. The rational cyclic-isogeny classification permits only ℓ=3. At each displayed good prime the Frobenius characteristic discriminant is 2 modulo 3, excluding every rational three-line. As existence of an odd-prime isogeny is invariant along two-edges, these are the unique split vertices of their rational isogeny classes. [Rational cyclic isogenies, Theorem 1.1](https://par.nsf.gov/servlets/purl/10563321)

## Exact height and index bounds

Use the half-logarithmic canonical height. The column d gives a strict lower bound 1/d for every nonzero free-lattice vector. The column s₂ is the valuation of the unique even difference among p,q,q−p.

| Source | d | s₂ | Odd-prime cost on 4R | Bits after four doublings | Generator height upper bounds | Index bound | Reduction witnesses |
|---|---:|---:|---|---|---|---:|---:|
| (1,11,9890) | 4 | 2 | 0 | 528, 1137, 1354 | 0.715, 1.540, 1.834 | 22 | 21 |
| (1,14,11999) | 6 | 2 | 2/3·log 13 | 1053, 1111, 1219 | 1.426, 1.505, 1.651 | 55 | 45 |
| (1,15,1162) | 7 | 2 | log 3 | 561, 711, 781 | 0.760, 0.963, 1.058 | 32 | 30 |
| (7,8,28799) | 4 | 6 | 0 | 942, 1397, 1717 | 1.276, 1.892, 2.325 | 37 | 33 |
| (1,12,809101) | 3 | 4 | 2/3·log 3 | 2123, 2920, 5743 | 2.875, 3.954, 7.775 | 97 | 72 |
| (3,7,236134) | 4 | 3 | 2/3·log 7 | 1250, 1820, 2716 | 1.693, 2.464, 3.677 | 62 | 51 |

At an odd prime ℓ of root collision depth s, translate a colliding branch to zero and truncate the abscissa valuation to t in [0,s]. The doubling forms (n²−pq m²)² and 4nm(n−pm)(n−qm), in translated coordinates when needed, have common valuation 2t and next truncated valuation f(t)=min(2t,2s−2t). At equal leading valuations the doubled abscissa already reaches the truncation s. This formula includes t=0 and t=s. The discounted cost in canonical height is t(2s−t)log(ℓ)/(4s). Indeed its coefficient solves F(t)=t/4+F(f(t))/4. Thus the correction at 4R is bounded by the maximum of F(f(f(t))) over the finitely many t. These exact maxima give the odd-prime column. [Duplication valuations](../four-input-149-187-211/CompleteSplitClasses.md)

At 2, an integral root shift leaves one odd root and one even root of valuation s₂≥2. An odd numerator gives odd duplication numerator. For an even numerator with valuation t, when 2t≠s₂ the duplication numerator's valuation is 2 min(2t,s₂). In the exceptional equality the denominator valuation is 2+s₂≤2s₂. Hence the common valuation is at most 2s₂ and the discounted cost is at most s₂log(2)/3. On 4R and its subsequent doubles the real abscissa is at least q. The archimedean cost is at most log(q/(q−p))/3. It follows that

    16 ĥ(R) ≥ (log q)/6 + log(q−p)/3 − s₂log(2)/3 − odd-prime cost > 16/d.

The last inequalities are checked by integer arithmetic. Clear rational log coefficients by a common multiple L of 6 and all 4s. For the resulting positive rational number N/D use Nᵈ·1000^(16L)>Dᵈ·2719^(16L), with e<2719/1000 from its Taylor series. The generator height upper bounds follow from the displayed bit lengths times log(2)/512, since every subsequent reduced numerator is at most the fourth power of the preceding numerator.

Disjoint open balls of radius 1/(2√d) in the full rank-three lattice give a lower covolume bound π/(6d^{3/2}). Hadamard’s determinant inequality for the three generators bounds the index squared by less than four times d³ times the product of the three height upper bounds. For every odd prime within each resulting index bound, good-prime reductions exclude a divisible coefficient combination by three independent linear constraints modulo that prime. The verifier recomputes all 252 reduction witnesses, up to residue characteristic 3701.

## All destinations and a divisor sieve for all origins

| Source | Gram lower bound | Coefficient caps | Words | Pruned | Translates | Destinations | Divisors tested |
|---|---:|---|---:|---:|---:|---:|---:|
| (1,11,9890) | 0.649 | 52 → 14 | 12195 | 12015 | 719 | 11 | 22367 |
| (1,14,11999) | 0.523 | 58 → 16 | 17969 | 17778 | 763 | 14 | 13119 |
| (1,15,1162) | 0.557 | 57 → 15 | 14896 | 14678 | 871 | 18 | 28977 |
| (7,8,28799) | 0.811 | 47 → 13 | 9842 | 9710 | 527 | 6 | 23571 |
| (1,12,809101) | 0.751 | 49 → 13 | 9842 | 9762 | 319 | 6 | 16659 |
| (3,7,236134) | 0.696 | 51 → 14 | 12195 | 12085 | 439 | 8 | 27999 |

The pinned interval and elliptic-logarithm proof runs on each full basis with torsion exponent two. For a surviving destination Z=n/m and positive target origin H, write j=Z/H=1+ax≥2. Positivity gives jqm<n. The other two target ratios must be the positive integers j(n−pm)/(n−pmj) and j(n−qm)/(n−qmj).

Set D=n−pmj. An integral second ratio forces D to divide j(n−pm). Multiplying by pm and reducing modulo D shows that D divides n(n−pm). Conversely every possible j can be recovered from a positive divisor by j=(n−D)/(pm). Enumerate these divisors, check both ratios and their square product, and take x as the gcd of the three ratios after subtracting one from each. Dividing those differences by x reconstructs the primitive coefficients. An independent rational-square check verifies that the origin lies on the required twist. Every divisor list is certified by an exact factor product and trial primality proofs; the largest factor prime is 809101. This checks 132692 divisors, covering the 168101231 direct j candidates. The six certificates include all coefficient words, torsion shifts, origins and positive square roots. [All-height proof](../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs)

Run `node verify.mjs` in this directory. The shared all-height module accepts a terminal origin routine as an optional third argument. Existing callers continue to run their original all-origin sieve. The previous four complete classes can also be replayed by running `node ../four-input-149-187-211/verify.mjs`.
