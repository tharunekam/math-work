# Exactly matching moments of the four supertiles

For an arbitrary rational letter coding f, let F_h(t) be the four-vector of position-generating polynomials of the coded depth-h substituted words, with the initial position weighted by 1. With L,R as in dyadic-circulant.md, F₀=f and F_{h+1}=(L+t^{2^h}R)F_h. Pass to the three contrasts f₂−f₁, f₃−f₁, f₄−f₁. The induced three-by-three matrix is

B(t)=[ [1−t,t,0], [−t,0,t], [0,1,0] ], det B(t)=t(t−1).

The matrix B(1)^3 vanishes. Put T(t)=B(t⁴)B(t²)B(t). All entries of T are divisible by t−1. Its normalized value there is

C=T′(1)=[ [5,−1,−4], [2,2,−2], [1,−1,0] ], det C=8.

For r≥1, the depth-3r contrast equals T(t^{8^{r−1}})⋯T(t) times the initial contrast v. Thus it is divisible by (t−1)^r and its exact leading three-vector at t=1 is

8^{r(r−1)/2} C^r v.

If f is nonconstant, this vector is nonzero since C is nonsingular. Every pair of supertiles has equal ordinary positional moments through degree r−1. At least one pair differs in degree r. This follows by differentiation, since derivatives give falling-factorial moments and these form a triangular basis of polynomials.

For the original coding v=(1,2,3)^T, C^r v has entries 7−4·2^r−2·4^r, 4·2^r−2·4^r, and 7−4·2^r. Indeed its three eigencomponents for eigenvalues 1,2,4 are respectively (7,0,7), (−4,4,−4), (−2,−2,0). For r≥2 the three entries are distinct and nonzero. Every pair of distinct parent letters is therefore distinguished by its degree-r moment. For r=1 the parents 1 and 3 still have equal first moment.

This exact cancellation calculation supplies reduction data for the full nonvanishing question. Moment differences alone do not determine the ranks of all shifted Hankel matrices.
