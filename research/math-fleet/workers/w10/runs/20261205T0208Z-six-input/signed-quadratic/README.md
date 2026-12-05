# All-height classification for quadratic signed-ordinate deformations

On each of twelve published five-mark rows, take any signs for the source ordinates Y_i. A different triple of distinct positive integer slopes cannot have square values at the same five inputs whose signed ordinates belong to the real linear span of Y, 1, x and x². Across all rows the only surviving triples are the twelve original examples, each on its own five inputs. This covers all monic quadratic ordinate deformations at every coefficient and parameter height. An arbitrary new ordinate vector on those five inputs can lie outside this span; the original six-input question remains open.

## From an interpolation to a hyperplane

Let G=∏(X−x_i), d_j=Σ Y_i x_i^j/G′(x_i), h=X²+uX+v and H be the quartic interpolating Y_i h(x_i). Its leading coefficient is ℓ=d₂+u d₁+v d₀. Put s=−2ℓ. The degree-four terms cancel in F_s=F+2sH+s²h² and F_s(x_i)=(Y_i+s h(x_i))². Rational-square normalization at the origin and splitting F_s/F_s(0) into three distinct positive integral slopes give the required five marks. More generally, the normalized signed ordinate vector of every successful real deformation lies in the stated span.

The rational weights λ_i=(d₁−d₀ x_i)/G′(x_i) annihilate that span. The input checker verifies all four relations and that the vector of weights is nonzero for each source sign choice. The target positive square roots can take a separate sign vector ε. Accordingly there are 12·16·16=3072 sign cases, with both overall signs normalized away. Write w_i=λ_i ε_i. Every candidate triple sorted as a<b<c satisfies

    Σ w_i √((1+a x_i)(1+b x_i)(1+c x_i)) = 0.

## Bounding the three slopes

All bounds below apply to exact real numbers. Integer outward dyadic intervals of 256 bits for the first two stages and 192 bits for the third certify the numerical inequalities. No ill-conditioned or algebraically exceptional case was left behind.

1. Divide by √(abc). For t∈[0,1], (1+t)^(3/2)−1≤2t. Since 1≤x_i and a≤b≤c this gives a |Σ w_i x_i√x_i|≤2Σ |w_i|√x_i. Each of the 3072 denominator intervals excludes zero. The largest upper bound for a is 1254 and the sum of the upper bounds is 14297.
2. For a fixed candidate a put v_i=w_i√(1+a x_i), S₀=Σv_i x_i, S₁=Σv_i. Dividing the original equation by √(bc) gives Σv_i√((x_i+1/b)(x_i+1/c))=0. The elementary inequality x≤√((x+1/b)(x+1/c))≤x+1/b first gives b|S₀|≤Σ|v_i|. All 14297 denominator intervals exclude zero. For the sharper enclosure let u=1/b and v=1/c. The exact difference between x+(u+v)/2 and √((x+u)(x+v)) is (u−v)²/[4(x+(u+v)/2+√((x+u)(x+v)))]. Thus it is between zero and 1/(8b²x). With E=Σ |v_i|/(8x_i) this gives b²|S₀|≤b|S₁|+E, and b²|S₀|≤E if S₀,S₁ have the same sign. The reverse triangle inequality gives b|S₀|≥|S₁|/2−E/b when their signs differ. Integer ceilings and floors reduce the initial 50,776,319 (sign,a,b) cases to 2,616,449. Here b≤238358.
3. For each remaining pair put r_i=x_i(1+a x_i)(1+b x_i), S=Σw_i√r_i, T=Σw_i√r_i/(2x_i), U=Σ|w_i|√r_i/(8x_i²). Expanding √(1+1/(cx_i)) to first order gives |Sc²+Tc|≤U, since the absolute Taylor remainder is at most 1/(8c²x_i²). After changing signs so S>0, any known lower bound l≤c implies −T−U/l≤Sc≤−T+U/l. The implementation iterates this enclosure starting with l=b+1. If the S interval contains zero, exact rational squareclass comparison determines whether S vanishes; for S=0 and T≠0 use c≤U/|T|. There were zero unresolved precision cases and zero wide intervals left unchecked.

In total 55,042 nonempty ranges contained 57,556 signed coefficient candidates. Testing all five original products by integer square root and checking the signed relation exactly gave 206 signed hits. All 192 source sign cases recover their original triple and five exact ordinates; alternate output signs account for the excess occurrences. The maximum c in the search is 1,183,924,204. A separate replay of the final ranges agrees on every hit. An additional independent proof/source review checked the inequalities, dyadic sign arithmetic, integer rounding, exceptional branches and receipt counts. It did not rerun the full enumeration.

## Three exploratory calculations

The direct common-denominator grid used u=U/D, v=V/D, |U|,|V|≤32, 1≤D≤4 and gcd(U,V,D)=1. Of 2,741,952 pencil/parameter instances, eight had a positive rational-square origin and failed the sign or integrality requirement on the symmetric coefficients.

For fixed v, ℓ is free because d₁ is nonzero in every source case. Write H(0)=αℓ+β(v), then parametrize the origin square by K=1+zℓ. The equation gives ℓ=(−4β−2z)/(z²−4(v²−α)). The rational v,z grid with numerators from −9 to 9 and denominators through 3 produced 322,752 instances. Exactly one has zero origin and the rest fail the coefficient requirements.

The third exploration prescribed h=(X−r)(X−t), r=−1/m, 1≤m≤10000, t arbitrary rational. Evaluating the Lagrange interpolant gives H(r)=−G(r)(d₁−td₀). Consequently F_s(r)=0 is a quadratic in t even though its height is unrestricted. The 1,920,000 tested slopes gave 928 rational other roots, all at original slopes; 464 simply reproduce F, and all other cases fail. The three exploratory searches together produced 3,065,614 distinct source-sign and (u,v) combinations, with cross-slice overlaps removed. The separate audit rechecks the grid's eight rational origins, the full prescribed-branch discriminants, overlap counts and an involution calibration on each source. The twelve calibrations return the exact original positive integer slopes and known ordinates by applying the same quadratic shift twice to rational ordinate data.

## Reproduce

Start next to the existing published/table.json and signed-interpolation/hunt.py. Extract forms.jsonl from the signed-interpolation certificate archive for the hyperplane formulas. Run search.py separately with grid, param and branch, then audit.py. For the all-height result run gap.py, second.py, refined.py, third.py and closure_check.py in that order. The final output records every necessary c range. Inputs, source and data digests bind this standalone research calculation. No Lean entry for the full-six statement or for this hyperplane classification is claimed.
