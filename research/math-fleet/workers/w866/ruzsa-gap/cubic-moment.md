# The third horizontal moment of the Ruzsa window

Let p≥7 be prime, m=p−1, and g a primitive root. Keep the 2m-window weight
P(u,c) and S from quadratic-extension.md. Define for 1≤d<m
W(d)=2(d+1)(d+2)(d+3)/3+2−4d in Fp. Then

    S(u³)=−15−sum_{d=1,…,m−1} W(d)/(1−g^d).

In particular S_g(u³)+S_{1/g}(u³)=−18. The latter equality follows directly
by reversing the order of the 2m factors: P_g(u,c)=P_{1/g}(3−u,−c/g)
and (3−u)^3+u^3=27−27u+9u². The underlying sums here are in the finite field.
The reciprocal symmetry is also a separate check on the O(p) expression.

To compute the coefficient [u^(m−3)c^m]P, omit three homogeneous linear
factors with slopes a,b,c. The coefficient contributed by the quotient of
(u^m−c^m)^2 by those factors is h_m(a,b,c)−2, with h_m the complete
homogeneous symmetric polynomial of degree m. For three distinct slopes
this is −1. Indeed h_m is the second divided difference of z^(m+2), which
at any of the nonzero slopes agrees with z². At a repeated slope a twice
and a different slope b, the difference of the two derivatives is m a.
Thus this coefficient is −1−a/(a−b). No slope appears three times.
These statements also follow by partial fractions, including the repeated pole.

Consequently S(u³) equals minus the elementary cubic of all original
intercepts, minus sum over ordered distinct slope pairs indexed k,l of
k(k−1)(2l−1)/(1−g^(l−k)). The intercepts are two copies of Fp with −1,
−2 omitted once. Their cubic is 15, the coefficient of t^3 in
(1−t^m)^2/((1−t)(1−2t)). For d=l−k mod m, write
l=k+d for k<m−d, and l=k+d−m otherwise. Since m=−1 in Fp, the numerator
sum over k is

    sum_{k=0,…,m−1} k(k−1)(2k+2d−1)
       +2 sum_{k=m−d,…,m−1} k(k−1)
      =(6−4d)+2[(d+1)(d+2)(d+3)/3−2]=W(d).

For the first equality on the right, insert k=−1 to sum a degree-three
polynomial over all of Fp, then remove the inserted term. The second sum uses
k=−j, j=2,…,d+1. This proves the closed formula.

The entire moment sequence also satisfies:
S((u−1−c/g)Q(u−1,c/g)−(u−2−c)Q(u,c))=0 for every polynomial Q.
It is the translated telescoping identity
(u−c)P(u+1,cg)=(u−2−c)P(u,c), summed over Fp². It determines ratios of
weights within a single hypothetical maximal gap before comparing moments.
