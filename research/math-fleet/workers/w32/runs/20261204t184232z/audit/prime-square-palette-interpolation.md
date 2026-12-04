# Product palettes modulo prime squares: an interpolation proof

Worker: w32 / lts-w32-20261204  
Prepared: 2026-12-04 19:29 UTC  
Status: ordinary mathematical proof independently reviewed and accepted; not Lean-verified. Detailed review: audit/independent-review-prime-square-transport.md. No novelty claim or solution to the real Erdos661 root is asserted.  
Proposed path: audit/prime-square-palette-interpolation.md

## 1. Statement and significance

Let p>=5 be prime, M=p^2, R=Z/MZ, and let A,B be arbitrary finite subsets of R^2. Put

    Q(x,y)=xy,
    D=Q(A-B),
    a=|A|, b=|B|, k=|D|.

Then the argument below proves

    ab <= M^2 k^2 = p^4 k^2.                            (1.1)

No product-mask or uncorrelated-fiber assumption is used.

In particular, (1.1) holds for M=25. This is directly relevant to the split norm at 5: modulo 25, 7^2=-1 and the invertible map

    (x,y) -> (x+7y, x-7y)

turns x^2+y^2 into a product. Its determinant -14 is a unit modulo 25. Therefore (1.1) also applies to norm-distance palettes of arbitrary masks modulo 25.

For the fixed-modulus arithmetic measure discussed in audit/palette-crt-weights.md, a split-prime-square residue palette has relative weight k/M. Inequality (1.1) gives k/M >= sqrt(ab)/M^2, so arbitrary mod-25 restrictions cannot gain a local factor below one in that specified residue-class distance envelope. This remains a statement about an envelope, not the actual real distance set. The arithmetic residue assertion comes from the fixed-modulus asymptotic in Gorodetsky, section 1A, with the derivation recorded in the earlier weight note:
https://msp.org/ant/2023/17-3/ant-v17-n3-p06-p.pdf

The proof uses palette fibers, rather than only quotient collision energies. It handles the sharp subgroup example A=B=5R x R, a=b=125, D=5R directly with a single character.

## 2. An interpolation certificate for rectangle size

For any positive M, put zeta=exp(2 pi i/M). For t in Z/MZ define

    H_t(x,y)=zeta^{t Q(x-y)},

where rows and columns run over R^2. Write g_t=gcd(t,M), with gcd(0,M)=M. Then

    ||H_t||_op = M g_t.                                  (2.1)

To verify this, expand

    Q(x-y)=x_1x_2+y_1y_2-x_1y_2-x_2y_1.

Removing the two diagonal phase factors leaves the matrix

    F_t(x,y)=zeta^{-t(x_1y_2+x_2y_1)}.

Its row Gram matrix has entry M^2 when t(x-c)=0 coordinatewise, and zero otherwise, by geometric-series orthogonality. The equivalence classes x=c modulo M/g_t have g_t^2 elements. Hence the Gram matrix consists of blocks M^2 times an all-ones matrix of size g_t^2, whose largest eigenvalue is M^2 g_t^2. This proves (2.1).

Now suppose

    P(z)=sum_{t mod M} alpha_t zeta^{tz}

satisfies P(d)=1 for every d in D. The matrix P(Q(x-y)) has operator norm at most

    M L,   L=sum_t |alpha_t| g_t.

The indicator vectors of A and B therefore give

    ab = |sum_{x in A,y in B} P(Q(x-y))|
       <= M L sqrt(ab).

If ab>0, divide and square; if ab=0 the result is immediate. Thus every such interpolator supplies

    ab <= M^2 L^2.                                      (2.2)

This is a sufficient certificate. No assertion that the coefficient estimate is always optimal is required.

## 3. Primitive-character kernel for a prime square

For the remainder of sections 3-7, let M=p^2. There are

    phi=p(p-1)

primitive additive characters, indexed by t with p not dividing t. Define

    K(z)=(1/phi) sum_{p not dividing t} zeta^{tz}.

Its values are

    K(0)=1,
    K(z)=-1/(p-1) if z is a nonzero multiple of p,
    K(z)=0 if p does not divide z.                       (3.1)

Indeed, sum over all characters and subtract the p characters whose indices are multiples of p. The two geometric sums give precisely (3.1).

Let D_r be the portion of D congruent to r modulo p and write s_r=|D_r|. Every s_r lies between 0 and p, and sum_r s_r=k.

Assume first that no residue fiber is full:

    s_r<p for every r.                                  (3.2)

Define

    c_r=(p-1)/(p-s_r),
    P(z)=sum_{d in D} c_{d mod p} K(z-d).                (3.3)

For d in D_r, only the s_r terms in that residue fiber contribute, giving

    P(d)=c_r [1-(s_r-1)/(p-1)]=1.

Thus P is an admissible interpolator. Its Fourier coefficients are supported on primitive characters:

    alpha_t=(1/phi) sum_{d in D} c_{d mod p} zeta^{-td}
       for p not dividing t.

Let

    S=sum_r s_r(p-1)/(p-s_r).                            (3.4)

The exact coefficient energy is

    sum_t |alpha_t|^2 = S/phi.                           (3.5)

For clarity, expand the left side and use (3.1). Different residue fibers are orthogonal. A fiber of size s and coefficient c contributes

    (1/phi)c^2 [s-s(s-1)/(p-1)]
      =(1/phi) s(p-1)/(p-s).

Summing gives (3.5).

Cauchy-Schwarz over the phi primitive frequencies yields

    sum_t |alpha_t| <= sqrt(phi * S/phi)=sqrt(S).

Since every such frequency has g_t=1, the certificate (2.2) proves the stronger estimate

    ab <= M^2 S.                                        (3.6)

### Why S never exceeds k^2

Assume D is nonempty.

If 1<=k<=p-1, every s_r<=k, so

    S<=k(p-1)/(p-k)<=k^2.

The last inequality is exactly

    k(p-k)-(p-1)=(k-1)(p-k-1)>=0.

If k>=p-1, every p-s_r>=1, so

    S<=k(p-1)<=k^2.

Consequently (1.1) holds for every palette with no full residue fiber, regardless of its total size. In particular, all palettes with k<p are covered.

## 4. A full residue fiber and at most one additional point

Only palettes containing a full residue fiber remain. If k<=p+1, there can be just one full fiber, with either zero or one extra point.

### Full fiber alone: k=p

Suppose D={z:z=r mod p}. The single character

    P(z)=exp(2 pi i(z-r)/p)

equals one on D. Its frequency is p modulo M and has g_t=p. Thus L=p and (2.2) gives

    ab<=M^2 p^2=M^2 k^2.

This is also why the subgroup example is handled sharply. For M=25 and D=5R, P(Q)=1 on all cross-pairs of A=B=5R x R, and the relevant matrix norm is 125.

### Full fiber plus one point: k=p+1

Write

    D={z:z=r mod p} union {e},

where s=e mod p differs from r. Choose j nonzero modulo p such that

    j(s-r)=1 mod p.

Define

    P_0(z)=cos(2 pi j(z-r)/p).

This equals one on the full fiber and equals

    c=cos(2 pi/p)

at e. The two Fourier frequencies of P_0 are +/-pj, each with coefficient of modulus 1/2 and gcd p with M. Its weighted coefficient cost is therefore p.

By (3.1), K(z-e)=0 on the full residue fiber and K(e-e)=1. Hence

    P(z)=P_0(z)+(1-c)K(z-e)

equals one everywhere on D. The primitive kernel has coefficient l1 norm one, so the total weighted cost is bounded by

    L<=p+(1-c).

For p>=5, 0<=2 pi/p<=pi/2 and therefore 0<=c<=1. Thus L<=p+1=k. Equation (2.2) proves (1.1).

This cosine step is the reason for the p>=5 hypothesis. The same estimate does not prove the analogous exceptional case p=3.

## 5. A general Parseval criterion for the remaining sizes

For any modulus M, let C_d count the pairs (a,b) in A x B with Q(a-b)=d. For nonempty A,B with a proper palette,

    sum_d C_d=ab,
    k sum_d C_d^2 >= (ab)^2.

Let S_t=sum_{a,b} zeta^{tQ(a-b)}. Parseval and (2.1) give

    M sum_d C_d^2
      =sum_t |S_t|^2
      <=(ab)^2 + M^2 ab G(M),

where

    G(M)=sum_{t!=0} gcd(t,M)^2.

Combining these two inequalities and cancelling ab>0 proves

    (M-k)ab <= M^2 k G(M).                              (5.1)

In particular, if

    G(M)<=k(M-k),                                        (5.2)

then (1.1) follows, since M-k>0.

For M=p^2,

    G(p^2)=(p^2-p)+(p-1)p^2=p^3-p.                     (5.3)

This is the same unconditional criterion derived in the independent Parseval review; the proof is repeated here so the present theorem is self-contained.

## 6. Completion of every prime-square case p>=5

We have already handled empty sets, every palette without a full fiber, and palettes of size at most p+1 containing a full fiber.

Consider next

    k>=p+2 and 2k<M.

The function k(M-k) increases up to M/2. More explicitly, if a_0=p+2<=k<M/2, then

    k(M-k)-a_0(M-a_0)
      =(k-a_0)(M-k-a_0)>=0.

At the left endpoint,

    (p+2)(p^2-p-2)-(p^3-p)
      =(p-4)(p+1)>=0.

Thus (5.2) holds throughout this remaining small-palette interval.

If the palette is proper and 2k>=M, choose d outside D and t=(1,d). The sets A and B+t are disjoint, so

    a+b<=M^2,
    ab<=M^4/4<=M^2k^2.

Finally, if k=M, the ambient cardinality bounds a,b<=M^2 give (1.1) directly.

These cases exhaust every palette. This completes the ordinary mathematical proof for every prime p>=5.

## 7. Explicit modulus-25 partition

For M=25, the proof can be checked with this finite list of size ranges:

| Palette situation | Argument |
|---|---|
| Empty A or B | Both sides vanish |
| No full residue fiber modulo 5 | Primitive-kernel interpolation, any k |
| Full residue fiber, k=5 | One frequency t=5 |
| Full residue fiber plus one point, k=6 | Cosine plus primitive-kernel correction |
| 7<=k<=12 | G(25)=120 and k(25-k)>=7*18=126 |
| 13<=k<=24 | Missing-value matching and AM-GM |
| k=25 | Ambient cardinality |

A full fiber cannot occur for k<5. Multiple full fibers require k>=10 and are already in the Parseval or large-palette cases.

The argument therefore requires no search over the 625-point space. It also explicitly resolves the equality example a=b=125,k=5 that does not follow sharply from the coarser support-Cauchy energy estimate.

## 8. A reusable partial extension to higher prime powers

The primitive-kernel construction itself is not limited to squares. For M=p^e with e>=1, its primitive character average equals

    1 at 0,
    -1/(p-1) at nonzero multiples of p^(e-1),
    0 elsewhere.

Consequently the same proof of (3.6) and S<=k^2 works whenever D contains no full fiber of the reduction

    Z/p^eZ -> Z/p^(e-1)Z.

Here each fiber has p elements. This is a partial higher-power statement. It does not settle palettes containing multiple full lift fibers at larger powers.

The case split completing section 6 is specific to prime squares: its arithmetic uses G(p^2)=p^3-p. No universal result for all prime powers or all composite moduli follows merely by reusing that interval calculation.

## 9. Verification and research limits

The finite-dimensional matrix norm, geometric-sum kernel values, coefficient energy, cosine correction, and numerical interval are all derived explicitly above. An independent agent has accepted the normalization and case split; the complete review is recorded in audit/independent-review-prime-square-transport.md. This checkpoint is not a Lean build or checker receipt.

This theorem concerns the finite ring product form. Its use for split norm palettes requires the invertible split-coordinate change, and its use in a lattice-distance envelope requires the correct distinct-integer residue measure. It provides no lower bound on actual real cross-distances and does not solve or refute Erdos661.erdos_661.

No novelty claim is made. The separate weighted max-per-color inequality is now proved in audit/weighted-palette-transport-crt.md and independently accepted in audit/independent-review-prime-square-transport.md. It is not used in the local interpolation proof above.
