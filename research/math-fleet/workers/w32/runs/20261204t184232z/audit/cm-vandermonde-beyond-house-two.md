# A uniform linear distance bound for CM windows beyond house two

Let K be any CM field with a fixed complex embedding, let a bar denote
its complex conjugation, and let R>0. Set

    P_R(K) = {x in O_K : |sigma(x)| <= R for every embedding sigma}.

Take any two n-element subsets A,B of P_R(K). Fixing the chosen
embedding identifies them with points in the Euclidean plane. Let D
be the number of their distinct cross distances.

For every

    R < R_* = sqrt(1+2 sqrt(21)/3) = 2.013715586497729...,

there is a constant c_R>0, independent of the field, degree, and n,
such that

    D >= c_R n.                                                       (1)

At R=2 one can take c_R=1/8184. More precisely,

    D >= max(1,(n-2)/4092)                                          (2)

for n>=1. The conclusion includes nonabelian fields, prime-power
conductor shells, arbitrary selections within the windows, and arbitrary
ramification or ideal class groups. The proof uses integral norms and
an explicit determinant estimate.

## A finite interval determinant estimate

Suppose m>=2 distinct algebraic integers alpha_1,...,alpha_m lie in a
number field M and all their embeddings are real. For each embedding
sigma suppose their images lie in a common interval of length L_sigma.
The lengths are positive because embeddings are injective. Then

    GM_sigma L_sigma >=
        4 exp(-log(m)/(m-1) - 2 log(2)/m).                           (3)

Here GM is the geometric mean over all embeddings, with multiplicity.
To see this, write V=product_{i<j}(alpha_j-alpha_i). It is a nonzero
algebraic integer, so the product over sigma of |sigma(V)| is a
positive integer. In particular its geometric mean is at least one.

On an interval [a,a+L], the monic degree-j polynomial

    C_j(t) = 2 (L/4)^j T_j(2(t-a)/L-1),   j>=1,

has supremum at most 2(L/4)^j. Indeed the Chebyshev polynomial T_j
satisfies T_j(cos u)=cos(ju) and has leading coefficient 2^(j-1).
Take C_0=1. Replacing the monomial columns of the Vandermonde matrix
by these monic polynomials preserves its determinant. Hadamard's
inequality on the m columns gives

    |sigma(V)| <= m^(m/2) 2^(m-1) (L_sigma/4)^(m(m-1)/2).

Taking geometric means and isolating GM L_sigma proves (3).
This argument works in the original field K or any finite common
normal closure.

## A pin with a fixed squared distance

Let b be a nonzero point of B, put beta=b bar(b), and let delta be a
squared cross distance from b. Write delta for the algebraic integer
(a-b)(bar(a)-bar(b)) in the totally real subfield of K. A fixed
physical embedding is injective, so two equal real squared distances
give equality of these field elements.

Choose one point from each distinct origin radius on the circle
centered at b with squared radius delta. Write their squared origin
radii as alpha_i=a_i bar(a_i). For each embedding sigma, conjugation
in a CM field agrees with complex conjugation under sigma. Thus

    0 <= sigma(alpha_i) <= R^2,
    0 <= sigma(beta) <= R^2,
    0 <= sigma(delta) <= 4R^2.

Put u=sqrt(sigma(delta)) and v=sqrt(sigma(beta)). The triangle
inequality for sigma(a_i), sigma(b), and the origin gives

    (u-v)^2 <= sigma(alpha_i) <= R^2.

All the conjugate radii therefore lie in an interval of length

    L_sigma = R^2-(u-v)^2.                                          (4)

Suppose delta!=beta. The difference t=delta-beta is a nonzero
algebraic integer, so GM_sigma |sigma(t)|>=1 and
AM_sigma |sigma(t)|>=1. Since min(u,v)<=R and |u^2-v^2|=|sigma(t)|,

    (u-v)^2 >= h_R(|sigma(t)|),
    h_R(y) = (sqrt(R^2+y)-R)^2  for y>=0.

Indeed the smaller of u,v is some w<=R and the positive difference
is sqrt(w^2+y)-w, a decreasing function of w. The function h_R is
increasing and convex. Directly,

    h_R(y)=2R^2+y-2R sqrt(R^2+y),
    h_R'(y)=1-R/sqrt(R^2+y),
    h_R''(y)=R/(2(R^2+y)^(3/2)).

Jensen's inequality now gives AM_sigma (u-v)^2>=h_R(1). When
there are at least two radii, apply AM--GM to the positive lengths
in (4) to obtain

    GM_sigma L_sigma <= Q(R) := R^2-h_R(1)
                             = 2R sqrt(R^2+1)-R^2-1.                (5)

Combining (3) and (5) shows that m distinct origin radii on this
nonexceptional pin circle would require

    4 exp(-log(m)/(m-1)-2 log(2)/m) <= Q(R).                          (6)

The left side tends to four. With x=R^2, the inequality Q(R)<4
is equivalent to 4x(x+1)<(x+5)^2, or 3x^2-6x-25<0.
Its positive root is 1+2 sqrt(21)/3. Thus Q(R)<4 for all R<R_*.

Choose any integer m_R>=2 for which the left side of (6) exceeds Q(R).
Selecting a subset of m_R radii if needed shows that every squared
distance delta!=beta at a nonzero pin has at most m_R-1 distinct
origin radii. An origin-centered circle and a circle centered at
b!=0 have at most two common points. This follows by subtracting
their two circle equations to obtain a line, which intersects a
circle in at most two points. The radius-zero cases only reduce the
count. Each such distance therefore occurs at most 2(m_R-1) times
among the points of A.

## The single exceptional circle per pin

At a given b!=0 the only value omitted from this argument is
delta=beta, whose circle has center b and passes through the origin.
For n>=3 choose two distinct nonzero pins b_1,b_2 in B. Their two
exceptional circles have distinct centers and meet in at most two
points. If E_i is the part of A on the i-th exceptional circle,
then |E_1|+|E_2|<=n+2. One pin consequently has at least (n-2)/2
points outside its exceptional circle. At that pin we have proved

    D >= (n-2)/(4(m_R-1)).                                          (7)

For n>=4 the right side is at least n/(8(m_R-1)). For 1<=n<=3 the
simple bound D>=1 is sufficient for the same linear statement. The
proof covers collinear masks and overlapping colors as well.

At R=2, Q(2)=4-(sqrt(5)-2)^2. Set m_R=1024. The exponential lower
bound exp(-t)>=1-t and log 2<1 give a lower bound strictly greater
than 4-48/1023 on the left side of (6). Since sqrt(5)>29/13,
(sqrt(5)-2)^2>9/169>48/1023. This contradicts (6), so m_R=1024
is admissible. Formulae (2) and (1) follow.

## Scope

A common translation and planar similarity preserve all distance
cardinalities, so any configurations admitting such a representation
with the stated archimedean house restriction satisfy the same bound.
The determinant estimate allows the field and its degree to vary
arbitrarily. At R>=R_* the inequality Q(R)<4 used above ceases to
hold. This particular argument leaves those larger windows and the
unrestricted planar problem open.

This is an ordinary mathematical proof. The existing upstream Lean
conjecture requires a separate argument outside the family in (1).
