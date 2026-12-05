# Rational division of the marked points on split models

For $(a,b,c)$ put $D=abc$ and use the monic model $Y^2=(X+ab)(X+ac)(X+bc)$, with $X=Dx$ and $Y=Dy$. The 412 original W122 models with at least three inputs merge into 381 primitive models after dividing the coefficients by their common gcd and multiplying the inputs by that gcd. On each model we take the abscissae of all signed sums of the original marked points, including $(0,D)$, up to the indicated sum of absolute integer coefficients. We include every rational 2-torsion translate.

## Exact rational halving

For an affine rational point $P=(X,Y)$ on $Y^2=\prod(X-e_i)$, a rational half exists exactly when all $X-e_i$ are rational squares. Necessity follows from the tangent formula. With $a,b,c$ denoting the three branch differences at the point being doubled, the numerator of $X(2Q)-e_1$ over the square denominator $4Y(Q)^2$ is $(ab+ac-bc)^2$. For the converse choose $r_i^2=X-e_i$ with product $-Y$, and set $s=r_1+r_2+r_3$ and $h=r_1r_2+r_2r_3+r_3r_1$. The point $(X+h,-Y-sh)$ has tangent slope $-s$ and doubles back to $P$. Its four rational 2-torsion translates give all four halves. The implementation checks the curve equation and doubles every recovered half by the rational group law. Eight identities supporting this formula and torsion translation were kernel-checked in `RationalHalving.lean`.

Repeatedly taking all rational halves until the finite point set stops growing proves closure under arbitrary powers of two for the specified source pool. Infinity and all its rational halves are already accounted for. The reported numbers count finite abscissae and identify the two signs of a point.

| Signed radius of the original generators | Initial finite abscissae | After one division | After two | After three |
| --- | ---: | ---: | ---: | ---: |
| 5 on 381 primitive W122 curves | 225,631 | 233,045 | 233,089 | 233,089 |
| 8 on the same curves | 903,519 | 954,073 | 954,505 | 954,505 |

Neither extra division depth at radius eight enlarges the set. In the original normalization each radius has 1,213 positive marked inputs summed over the 381 models. All were already represented before division. The largest individual count is five.

## Changing the origin after division

To search for genuinely new normalized models, include at least one newly recovered abscissa in a pair. At every rational origin above the three roots and in either affine orientation, the quotient $g/(o-e)$ must be a positive integer, where $g$ is the rational gcd of the two coordinates minus the lower root $e$. The gap to the top root bounds this quotient. Enumerate it without a cutoff, recover the primitive rational step and test every pool abscissa at each surviving origin. Finite-pole charts add no new cases because the pool and its initial subpool are each closed under rational 2-torsion translation. On the abscissae, changing to a finite pole differs from that translation by an affine map. Every output ordinate is checked by exact squaring on the new cubic.

At radius five the two orientations examined 1,450,306 pairs with at least one new abscissa. Exactly 121 passed the necessary branch-gap gcd filter, and one normalized pair remained. At radius eight the counts were 63,667,662 pairs and 179 gcd survivors. Four rational origins yielded the four primitive models below. The largest quotient tested by the complete origin loop was 50. Independent norm projections checked **every positive input through $10^{1000}$** on each model and returned exactly the two listed inputs.

| Coefficients | Inputs |
| --- | --- |
| $(7,120,391)$ | $1,7$ |
| $(11,21,38)$ | $4,40$ |
| $(13,27,58)$ | $8,194$ |
| $(31,66,85)$ | $2,120$ |

The 128 positive controls use the integral-doubling theorem. With only the marked point at $x=v$ supplied on $(1,4v+4,(4v+3)^2)$, the algorithm recovers the hidden mark $4v+1$ at the first division and recovers the model and both inputs in its unrestricted-origin pass. Every $1\le v\le128$ passed both checks.

## Exceptional Pell-ray models

The 2,765 distinct primitive models in `../coprime-shape-rays/ray-complete.jsonl.gz` have a known input $t$ at which **all three linear factors** are squares. The difference of the marked point and $(0,D)$ therefore has a rational half. Indeed, for the chord through the marked point and $(0,-D)$, evaluation at $e_i$ gives the identity $\ell(e_i)^2=(-e_i)(Dt-e_i)(X_{P_t-P_0}-e_i)$. The first two factors combine into a nonzero rational square since $(Dt-e_i)/(-e_i)$ is one of $1+at,1+bt,1+ct$. The halving formula then applies.

Starting with this half and $(0,D)$, up to two further rational divisions of generator combinations yielded 331,760 tested translated abscissae at signed radius five. The additional generator refinements occurred on five models, and all 2,765 constructed marks were recovered. For the unrestricted-origin pair test, the 762 models with $c<10^{15}$ were searched at original signed radius five and the other 2,003 at radius two. Their pools grew from 93,406 to 111,574 and from 54,081 to 70,105, respectively. Subsequent halving added nothing. All 703,164 tested pairs containing a new abscissa produced no normalized two-input model: six candidate origins passed integrality of the coefficients and input coordinates but failed the cubic-square check.

Compile `saturation_ball.cpp` and `saturate.cpp` with `g++ -std=c++20 -O3 -lgmpxx -lgmp`, placing the libraries after the source. For the original records, decompress `all-triple-models.json.gz` from the reverse-normalization directory and run `python marked_ball_inputs.py all-triple-models.json > inputs.txt`. Then `./saturation-ball 8 5 origins.jsonl < inputs.txt > points.jsonl` reproduces the point and origin files. The input generator verifies each original marked point. The positive controls and numerical receipts are included.

At signed radius seven from the constructed point and $(0,D)$ on all 2,765 Pell models, the original point set contained 626,935 finite abscissae. Successive exhaustive halving rounds gave 759,415, 759,415, 759,415, 759,415, 759,415, 759,415. The stable source set is therefore closed under arbitrary further rational halves. The census retained all constructed positive inputs.

For the Pell populations, `halving_inputs.py all|small|large ../coprime-shape-rays/ray-complete.jsonl.gz` emits the two original generators in the same format. The `refinement` option emits the alternate input for `saturate.cpp`. The `control` option emits the 128 tangent controls.
