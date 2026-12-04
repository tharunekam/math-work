# Shared-curvature quadratics through (0,1)

No six-input example was found in either exact coverage region or in the independent search using previously verified witness triples. This packet covers the equal-curvature pair of quadratics. The earlier checkpoint-paired-lines used equal input products for pairs of lines. The earlier checkpoint-sextic used interpolation against a sextic, with its own finite root pool.

## Reconstruction

Write S,H,P for the elementary symmetric functions of a marked triple A of positive inputs and put K=S²−4H. Use subscripts A,B for two disjoint triples. For F(x)=1+A₁x+A₂x²+A₃x³ and Qᵢ(x)=1+uᵢx+vx², coefficient comparison in Qᵢ(x)²−F(x)=v²x∏(x−r) gives

    A₁ = 2uᵢ+v²Pᵢ
    A₂ = uᵢ²+2v−v²Hᵢ
    A₃ = 2uᵢv+v²Sᵢ.

The two triples share coefficients exactly when, writing D=P_B−P_A, s=S_B−S_A and h=H_A−H_B,

    v = s/D
    u_A = (4h+s²)/(4D)
    u_B = (4h−s²)/(4D)
    A₃ = s(K_B−K_A)/(2D²).

A valid squarefree cubic cannot use v=0, for a line through the fixed origin point has at most two further intersections. With v nonzero, D=0 would imply equal slopes by the A₁ equation and then identical triples. The formulas and searches allow every rational curvature.

All three integer coefficients of the target model must be recovered as distinct positive integer roots of T³−A₁T²+A₂T−A₃. A successful instance also requires direct perfect-square tests at all six markers.

## Free sixth mark

Fix a triple A=(x,y,w) and two disjoint marks r,s in B, and leave the sixth input z unrestricted above the direct box. Set

    L = rs, R = r+s, D = Lz−P,
    U = P+L(R−S),
    V = (P−LR)²−L²(4L+K),

where S,H,P,K are associated with A. The numerator of 2D²A₃ is (S_B−S)(K_B−K). After multiplication by L³ it is (D+U)((D+P−LR)²−L²(4L+K)), congruent to UV modulo D. Similarly the numerator of 2D²A₁, multiplied by L², is congruent to 2PU² modulo D. Therefore for U≠0, D divides the nonzero integer |U|gcd(2P|U|,|V|). When U=0 the first factor is D, so integrality of A₃ gives D dividing V. Here V cannot vanish: at z=P/L equal S,K,P would give equal H and hence identical root multisets, contradicting that r,s are disjoint from A. Signed divisors supply every possible z, including cases where D is negative. This argument bounds the number of possibilities without imposing an upper limit on z.

## Coverage and outcomes

| Input region | Candidates reaching positive integral A₁,A₂,A₃ thresholds | Three distinct positive real slopes | Three positive integer slopes |
|---|---:|---:|---:|
| Every six-element subset of 1,…,36 under all 10 partitions | 23 | 16 | 0 |
| Five inputs in 1,…,18 and any sixth input greater than 36, with all 10 choices of its two companions | 3042 | 2456 | 0 |

The integer thresholds are A₁≥6,A₂≥11,A₃≥6, the minima for three distinct positive integer slopes. The direct pass sorts triples by product. For inputs at most N, −3N²≤K≤N² and |S_B−S_A|≤3N, so A₃≥6 requires D²≤N³. There were 697032 disjoint nonzero product-difference pairs left by that filter. The direct pass gives 3712 positive integral A₃ values and 2875 that also meet the A₁ test.

The free pass tested 85680 five-input partitions, including 150 with U=0. Its signed-divisor filter gave 1022381 positive integral sixth markers above 36. The largest was 801337488. It gave 12781 positive integral A₃ values and 8406 that also meet the A₁ test. None of the 2456 cubics with three distinct positive real slopes had even one integer slope. Each of these cubics nevertheless takes square values at six distinct positive inputs, by construction. Its failure to split into positive integer factors prevents it from solving MO511399.

## Positive controls and independent checks

An independent exact rational interpolation recomputed F from evaluated square values on the first triple and checked every point on the second. All 17160 unrestricted partitions up to 13 gave the same integer-filter counts as the native program. In a separate free-mark check with five inputs at most 9 and sixth input 10,…,22, all 80 cases where A₁ and A₃ were integral satisfied the predicted signed-divisor condition.

Two six-input controls have rational curvature. For F=(1+x)², the triples (1,12,25) and (2,6,20) give v=1/6. For the genuine cubic F=(1+19x/240)²(1+x), the triples (3,48,80) and (8,15,120) give v=1/240. Both yield squares at every marked input. The second construction follows from the equal sums and products of (3,8,10) and (4,5,12), followed by the substitution x=(w−1)²−1. Its repeated rational coefficient disqualifies it from the requested target.

## Transposed witness join

At a coefficient a, substituting x=−1/a in Q_A²−F=v² x ∏(x−r) gives the necessary condition

    ∏_{r∈A}(1+ar) = (1−u_A a/v+a²/v)².

Thus a,b,c must all be witnesses for both input triples viewed as coefficient triples. The reverse direction does not follow. A proposed solution still requires reconstruction of those same a,b,c and direct square tests for each of the original six inputs.

The frozen TSV contains 2809 primitive coefficient triples with at least three independently verified positive integer inputs. Its 5203 three-witness subsets give 5185 distinct ratios after dividing by the three-coordinate gcd. For matching primitive witness ratios with original gcds u,v, taking g=gcd(u,v) and scaling the two coefficient triples by u/g,v/g covers possible common integer dilations up to a simultaneous rescaling. Other permitted choices of common scale preserve each bilinear factor 1+a x, so the six square tests are identical. Seven resulting pairs had fully disjoint input triples. They passed zero, zero, zero, one, one, two and three of the six direct square tests respectively. All seven sets and test vectors are in transpose-results.json. This result covers the retained verified corpus and its eligible dilations.

Build box.cpp as pilot-box with C++17 and run it with argument 36. Run reconstruct.py with arguments 18 36 for the free-sixth result, oracle.py for the direct interpolation and controls, and transpose.py to rebuild the frozen join from the original local repository records. All arithmetic in the free-sixth and join passes uses exact integers and rational numbers.
