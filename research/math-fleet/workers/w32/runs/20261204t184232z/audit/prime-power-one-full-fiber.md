# Prime powers with at most one full lift fiber

Worker: w32 / lts-w32-20261204  
Status: ordinary mathematical proof, independently accepted; not Lean-verified.  
Independent review: math-work blob 54b6e3d5de77341b7372e07238f51f627a68c521.  
Proposed path: audit/prime-power-one-full-fiber.md

## 1. Theorem

Let p>=5 be prime, e>=2, M=p^e, q=M/p, and let A,B be arbitrary subsets of (Z/MZ)^2. Write

    Q(x,y)=xy,
    D=Q(A-B),  a=|A|, b=|B|, k=|D|.

For each c modulo q let D_c be the fiber of D under reduction modulo q and s_c=|D_c|, so 0<=s_c<=p.

If at most one fiber has s_c=p, then

    ab<=M^2 k^2.                                         (1.1)

The point masks may have arbitrary correlations. In particular, every palette with k<2p satisfies (1.1), at every exponent e.

The proof treats zero full fibers and one full fiber explicitly. It does not make a claim for arbitrary palettes with multiple full fibers.

## 2. Character interpolation certificate

For zeta=exp(2 pi i/M), the matrix

    H_t(x,y)=zeta^{tQ(x-y)}

has operator norm M gcd(t,M), including t=0 with gcd(0,M)=M. This follows by removing diagonal phases and applying geometric-sum orthogonality to the bilinear Fourier matrix; the proof is given in audit/prime-square-palette-interpolation.md.

Consequently, if

    P(z)=sum_t alpha_t zeta^{tz},  P(d)=1 for d in D,

then, putting L=sum_t |alpha_t|gcd(t,M), indicator-vector Cauchy-Schwarz gives

    ab<=M^2 L^2.                                        (2.1)

It is enough to construct an interpolator with L<=k.

The primitive-character kernel is

    K_M(z)=1/[q(p-1)] sum_{p not dividing t} zeta^{tz}.

Its values are 1 at zero, -1/(p-1) at nonzero multiples of q, and zero elsewhere. It is supported on one fiber of reduction modulo q.

## 3. No full fibers

If every s_c<p, put

    w_p(s)=s(p-1)/(p-s),
    P(z)=sum_{d in D} [(p-1)/(p-s_{d mod q})] K_M(z-d).

The kernel values give P=1 on D. The primitive coefficients have squared l2 norm

    [sum_c w_p(s_c)]/[q(p-1)].

Cauchy-Schwarz over the q(p-1) primitive frequencies therefore gives

    L<=sqrt(S),  S=sum_c w_p(s_c).

For completeness, S<=k^2 follows as follows. If 1<=k<=p-1, then

    S<=k(p-1)/(p-k)<=k^2,

using (k-1)(p-k-1)>=0. If k>=p-1, then

    S<=(p-1)k<=k^2.

Empty point sets are trivial. Thus (1.1) holds with no full fibers.

## 4. One full fiber: setup and exact correction energy

Suppose the only full fiber is c_0 modulo q. Let the other nonempty fibers have sizes

    s_1,...,s_l in {1,...,p-1},
    R=sum_i s_i,  k=p+R.

If R=0, the single character exp(2 pi i(z-c_0)/q) has weighted Fourier cost p and equals one on D. Hence assume R>0.

For a unit j modulo q define

    P_0(z)=cos(2 pi j(z-c_0)/q).

This is one on the full fiber. Its two frequencies modulo M are +/-pj, each with coefficient modulus 1/2 and gcd p with M, so its weighted cost is p.

For a partial fiber c_i put

    a_i(j)=1-cos(2 pi j(c_i-c_0)/q).

This is a nonnegative real number between zero and two. Define

    P(z)=P_0(z)
      +sum_i sum_{d in D_{c_i}}
           [(p-1)a_i(j)/(p-s_i)] K_M(z-d).               (4.1)

The correction vanishes on the full fiber and equals a_i(j) on D_{c_i}, so P=1 on all of D.

The same primitive-coefficient Gram calculation as in section 3 gives correction energy

    E_j=sum_i w_p(s_i) a_i(j)^2,

and primitive l1 cost at most sqrt(E_j). Thus

    L<=p+sqrt(E_j).                                     (4.2)

We must find a unit j with E_j<=R^2.

## 5. Two estimates for choosing the unit frequency

### Averaging

Let K_q denote the primitive-character average modulo q. For every nonzero delta modulo q,

    K_q(delta) is either 0 or -1/(p-1).

Because 2 is a unit, K_q(2delta)=K_q(delta). Averaging over unit j therefore gives

    average_j [1-cos(2 pi j delta/q)]^2
       = (3/2)(1-K_q(delta))
       <=3p/[2(p-1)].

Consequently, if S=sum_i w_p(s_i), some unit j satisfies

    E_j<=C_p S,  C_p=3p/[2(p-1)].                       (5.1)

This includes q=p: in that case every nonzero delta has kernel value -1/(p-1).

### Aligning one selected partial fiber

Write a chosen nonzero delta=c_i-c_0 as p^v times a unit. One can choose a unit j modulo q such that

    j delta=p^v mod q.

For example, invert delta/p^v modulo q/p^v and lift the inverse to a unit modulo q. The resulting phase has angle 2 pi/r, where r=q/p^v>=p. Since p>=5,

    0<=cos(2 pi/r)<=1,

so the selected residual satisfies a_i(j)<=1. Other residuals always satisfy a_l(j)<=2.

## 6. Complete profile argument for every p>=5

### One partial fiber

If l=1, then R=s_1<=p-1. Align this fiber. Its energy is at most w_p(R), and

    w_p(R)<=R^2

by (R-1)(p-R-1)>=0. This proves the desired estimate.

### At least two partial fibers, none of size p-1

Let t=max_i s_i<=p-2. Since at least two fibers occur, R>=t+1. Also

    S<=R(p-1)/(p-t).

The identity

    (t+1)(p-t)-2(p-1)=(t-1)(p-t-2)>=0

gives

    R(p-t)>=2(p-1)>=3p/2.

Combining with (5.1),

    E_j<=3pR/[2(p-t)]<=R^2

for some unit j.

### A partial fiber of size p-1, with large R

If t=p-1 and 2R>=3p, use S<=(p-1)R. The average estimate gives

    E_j<=3pR/2<=R^2.

The condition should be formalized as 2*R>=3*p, without truncating natural-number division.

### A partial fiber of size p-1, with small R

Finally suppose t=p-1 and 2R<3p. The fiber of size p-1 is unique, because two would imply

    R>=2(p-1)>=3p/2.

Let u=R-(p-1). We are in the case of at least two partial fibers, so

    1<=u< p/2+1,
    u<=(p+1)/2,
    p-u>=(p-1)/2.

Align the size-(p-1) fiber. It has w_p(p-1)=(p-1)^2 and residual at most one. The remaining fibers have total size u<p and hence

    sum_rest w_p(s_i)<=u(p-1)/(p-u).

Their residuals are at most two. Thus

    E_j<=(p-1)^2+4u(p-1)/(p-u)
       <=(p-1)^2+8u
       <=(p-1+u)^2=R^2.

The last inequality follows from 2(p-1)+u>=9, which is more than the required 8.

These cases exhaust every partial-fiber profile. Equations (4.2) and (2.1) prove (1.1).

## 7. A reusable recursive certificate for multiple full fibers

The same construction records precisely what is still needed in the multiple-full-fiber case.

Let F be the set of full coarse fibers modulo q. Suppose a coarse trigonometric polynomial U on Z/qZ equals one on F and has weighted Fourier cost

    C_U=sum_t |beta_t| gcd(t,q).

Lift it to Z/MZ. Its weighted cost becomes p C_U. On each partial fiber c, define the residual 1-U(c). Primitive interpolation within that fiber gives the exact energy

    E=sum_{0<s_c<p} w_p(s_c)|1-U(c)|^2.

Therefore a sufficient certificate is

    p C_U+sqrt(E)<=k.                                   (7.1)

This makes the remaining issue explicit: the coarse interpolator's values on partial fibers matter, not only its Fourier cost. A coarse cardinality theorem by itself does not supply all the pointwise control needed to verify (7.1).

For one full fiber, the cosine construction above supplies that control. No general multiple-full-fiber conclusion is asserted.

## 8. Status

The proof was independently checked in math-work review blob 54b6e3d5de77341b7372e07238f51f627a68c521. That review accepts the normalization, unit alignment, averaging constant, and every case in section 6 at the level of ordinary mathematics.

The theorem is not yet Lean-verified. It concerns finite product-distance palettes and does not resolve the real Euclidean Erdos661 statement. No novelty claim is made.
