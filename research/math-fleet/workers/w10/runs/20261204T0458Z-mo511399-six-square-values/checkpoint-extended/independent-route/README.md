# Six square values for a split cubic

Andrej Dujella's question asks for three distinct positive integer coefficients and six distinct positive integer inputs. Chris Sadowski's construction in the source gives five for infinitely many triples. The following computations have not found six. The square class of a positive integer is its unique squarefree part.

[Original question and Sadowski's family](https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square)

## Checking all normalizations of a finite set of rational points

Start with the four branch points of the rational map to the input coordinate, the three numbers −1/a, −1/b, −1/c and infinity. A change of input by a fractional linear map taking these four branch points to the three finite roots of another split cubic and infinity must take one of these four points to infinity. Choose that point as the pole. The resulting coordinate is either z=x or z=1/(x−pole), followed by an arbitrary affine change. Thus four charts and the two orientations exhaust all such maps. This concerns changes of the input coordinate respecting the map of degree two. It imposes no restriction on unrelated elliptic curves.

In one oriented chart let the three finite roots be e_i, write e=min e_i and W=max e_i−e. A prospective normalization with positive coefficients has its input origin q>max e_i and scale D>0, so z=q+D x and A_i=D/(q−e_i) must all be positive integers. For any mapped positive integer input, (z−e)/(q−e)=1+A_e x is an integer. If six points map, the rational gcd G of their six positive offsets z_i−e therefore satisfies G=m(q−e) for a positive integer m. Necessarily G>W. It suffices to enumerate the finite list q=e+G/m with 1≤m<G/W, a restriction which holds even for base points entirely outside the supplied rational-point pool.

For each such q the least positive rational scale D making all A_i integral is the rational lcm of the three q−e_i. Every larger admissible scale is an integral multiple of D. Any positive input integral at a larger scale remains integral at D, and gives the same three factors after scaling its input. The code tests each mapped point surviving this criterion with exact integer square roots. It first constructs the graph joining offsets whose pairwise rational gcd exceeds W, enumerates six-cliques, and checks their collective gcd. For rationals in lowest terms the gcd is gcd of numerators divided by lcm of denominators.

The input pools come from the elliptic-search worker. Its bounded generator-span pool contains 1,667, 1,623, 1,209, 1,021 and 641 finite input coordinates from the first five Sadowski curves. After adjoining the additional small rational coordinates on eight curves, the combined collection had a total of twenty qualifying six-cliques over all eight charts per curve. The listed search cap excluded zero surviving gcds. Direct tests found no six positive integral inputs at any base point for those finite collections. This result does not bound unenumerated points.

## Regular witnesses and doubling the zero-input point

If c=a+b+ab d with positive integer d, the identity c d+1=(a d+1)(b d+1) gives the regular witness d. On the curve y²=(ax+1)(bx+1)(cx+1), doubling the point (0,1) gives x=(ab d²−4)/(4c), by the tangent-and-chord formula. Suppose this value is a positive integer p and order a<b. The formula gives d>4p. Write d=4p+s, s≥1. Substitution gives

    4p(ab s − a − b) = 4 − ab s².

If 2≤a<b, the left side is positive and the right side negative. If a=1 then b=(4p+4)/(4p(s−1)+s²). For s≥2 this is at most one. Therefore s=1 and the only admissible family has b=4p+4 and c=(4p+3)². Conversely each p≥1 works. Equivalently (a,b,c)=(1,m+1,m²) with m=4p+3 and positive inputs p and m−2. This classifies the simultaneous regular and doubling conditions, a subsidiary construction with two forced inputs.

The 2-torsion translation associated with the root −1/c sends x to y=(c−a−b−abx)/(ab(cx+1)). If x,y were positive integers, this would imply c(1−abxy)=a+b+ab(x+y)>0, impossible for positive distinct a,b. The same reasoning holds after permuting the roots.

## Enumerating the third coefficient by square classes

For each fixed a,b,x set K=sf((ax+1)(bx+1)), write (ax+1)(bx+1)=K Q², and note K Q²≡1 modulo x. The product is a square exactly when cx+1=K y². All positive y arise in the classes y≡Qz modulo x with z²≡1 modulo x. The implementation obtains the complete roots of unity modulo x by the Chinese remainder theorem on prime powers, including the four roots for 2^e with e≥3, then enforces b<c≤C with integer end-point corrections. Each incidence determines c=(K y²−1)/x. Output lists the primitive coefficient triples with at least the chosen threshold of inputs. A nonprimitive example with six inputs would yield a primitive example by dividing a,b,c by their gcd and multiplying all inputs by that gcd.

A direct Python comparison checked all 1≤a≤6, a<b≤15, b<c≤3000 and 1≤x≤300, agreeing on all 1,418 primitive triples with at least two inputs. This is an implementation cross-check within that box.

The enlarged inverse-sieve box has a≤12, b≤160, c≤10¹¹ and x≤100,000. It enumerated 2,067,965,267 incidences for 1,842 coefficient pairs in 155.513 seconds. Its 105 primitive triples with at least four witnesses consist of 101 with four and four with five. The four-input rows do not preclude additional inputs outside the box.

## A split cubic for the regular-input construction

Let c=a+b+abt and choose a rational auxiliary parameter H. For a positive integer u≠−H satisfying

    ab (u−t)(u+H)² = 4H(au+1)(bu+1),

substitution proves cu+1=(au+1)(bu+1)((H−u)/(H+u))². The value of the cubic is therefore a rational square. Since the value is an integer, its square root is integral. Three distinct integral roots together with a distinct positive integral t give four inputs. The Sadowski specialization is a=1, H=b. Then choose h=(b−1)/(u+1) and t=((h−1)²u−4)/(h+1)². The other two roots of the cubic are determined by its quadratic quotient. Their discriminant is a rational square exactly when the following quantity is a square, except at degenerate h with h=0 or h=1:

    (h³+h²−h)t² + (2h³−2h²+4h−2)t + h³−2h²+3h−1.

For h=3 this becomes the familiar 33t²+46t+17. Another sign is possible for H. The regular triple (1,2,53) has t=25 and H=−2, with cubic roots 1,8,12 and a fifth input 840. The derivation here makes no historical-priority claim. `general_family.py` checked 2,202 rational h (reduced positive numerator and denominator at most 60, excluding one), over the first 10,000 congruence steps in each case. Of 22,019,882 eligible positive instances, 331 had square discriminant and 201 distinct coefficient triples gave four verified witnesses. `split_mutations.py` explored both H-values implied by each known point for each distinguished coefficient on 305 distinct input curves, and recovered no additional integral input.

If the three roots are u,v,w, put S=u+v+w−t and N=4uvw−tS². Vieta's equations yield

    ab = 8S/N,
    a+b = (S²−4St−4(uv+uw+vw))/N.

For S>0 and distinct positive a,b, 0<N≤4S. With t,u,v fixed this confines S to integer intervals next to the two roots of tS²−4uvS+4uv(u+v−t). For S=−L<0, t=L+u+v+w, and 1≤L²(L+u+v)−(4uv−L²)w≤4L. `inverse_split.cpp` tested 520,458,560 slices with 1≤t≤64, t<u≤2100 and u<v≤5000, recovering seven positive-H models. `inverse_negative.cpp` tested 791,885,037 admissible slices with 1≤u≤450 and u<v≤4000, recovering the two negative-H models (1,2,53) and (8,19,18419). All output triples were checked via exact integer arithmetic.

## Cremona's integral-point tables

`cremona-intpts-summary.json` binds all 50 input files to a Git blob and a SHA-256. Cremona's Table Seven supplies the integral x-coordinates on a global minimal Weierstrass model. Completing the square on that model with X=4x and Y=4(2y+a₁x+a₃) gives Y²=X³+b₂X²+8b₄X+16b₆. The scan requires two distinct branch roots among the listed integral x, then computes the third by Vieta and verifies it exactly. It adjoins the x-coordinates of doubles and pairwise sums and differences of the listed non-2-torsion integral points. Every qualifying projective chart with four or more positive integer inputs in the resulting finite collections was checked. Searches which kept only six-input candidate sets also gave the same answers in the first bin.

Across 3,064,705 listed curves at conductor <500,000, the scan explicitly identified 101,772 split cubics and tested 526,145 finite coordinate occurrences in 29,190 eligible collections. In 233,520 charts, 595 four-coordinate cliques passed the rational-gcd group test, and the bound cap excluded none. The scan recovered four distinct positive coefficient triples, including all five known inputs 1,4,24,97,17480760 on (1,5,26) from model 21840f2. None of the four had six inputs in the tested collections. The source describes its integral-point lists as hoped complete after cross-checks with Sage and Magma. This finite computation places no upper bound across the full rational points of these curves.

[John Cremona, Elliptic Curve Data, tables and computational provenance](https://johncremona.github.io/ecdata/)
