# The Mordell–Weil group of Sadowski's five-input pencil

Over the rational conic \(u^2=33t^2+46t+17\), the elliptic curve
\[
y^2=(1+x)(1+(12t+7)x)(1+(12t^2+19t+8)x)
\]
has Mordell–Weil group \(\mathbb Z^3\oplus(\mathbb Z/2)^2\). Choose the three sections with abscissae
\[
0,\qquad (21t+13-3u)/2,\qquad 4t+1.
\]
They give a basis of the free group. The specialization described below induces an isomorphism of the *entire* group over the conic with the specialized rational group.

Christopher Sadowski supplied the five-input family recorded by Andrej Dujella. Its inputs are \(t,4t+1,(21t+13\pm3u)/2\) and
\[
(16t^2+20t+5)(144t^3+276t^2+157t+24).
\]
The theorem here determines its rational section group. It allows specialized positive inputs coming from extra points of a particular fiber. [Dujella's MathOverflow question](https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square)

## A split integral model

Use the parameter \(v\) and abbreviate
\[
D=8+10v-v^2,\quad N=v^2-6v-8,\quad F=v^4+76v^2+64,\quad
G=5v^2-2v-40,\quad H=v^2-4v-8 .
\]
The inverse of the line parametrization through \((t,u)=(-1,2)\) gives \(t=N/D\) and \(u=2(v^2+8)/D\). Thus the function field of the conic is \(\mathbb Q(v)\). The scaled monic curve has roots
\[
0,\quad P=6D(v-4)(v+2)F,\qquad Q=4DvG^2,
\qquad Q-P=2D^2H(v-6)(3v+4).
\]
For a section with original coordinates \(x=A/D,\ y=B/D^3\), its monic point is \(X=GF(D+A),\ Y=GFB\). In order, the three displayed sections have the following numerators.

| \(A\) | \(B\) |
|---|---|
| \(0\) | \(D^3\) |
| \(v^2+2v-56\) | \(18432-7680v+4224v^2-288v^3-336v^4+48v^5\) |
| \(4N+D\) | \(4(2N+D)(3N+D)(4N+3D)\) |

The verifier checks \((D+A)(D^2+GA)(D^3+FA)=B^2\) at 29 integers. Each side has degree at most twelve, proving the identities.

## Injective specialization

Apply the split Gusić–Tadić criterion at \(v=-7\). Every nonconstant squarefree divisor of each \((e_i-e_j)(e_i-e_k)\) must have nonsquare specialization. Include \(-1,2,3\) among the constant square classes. The primitive irreducible factors that can occur are \(D,v-4,v+2,F,v,G,H,v-6,3v+4\). The quadratic discriminants are nonsquares. In a factorization of the even quartic \(F\), a pair of even monic quadratic factors would require discriminant \(76^2-256\) to be square. A non-even pair would be reflected quadratics with common constant \(8\) or \(-8\), whose quadratic coefficient would be \(16-a^2\) or \(-16-a^2\). Neither equals 76. Linear factors are excluded by strict positivity on the real line.

The following columns specialize independently in \(\mathbb Q^\times/\mathbb Q^{\times2}\) after adjoining the three constant columns in every row.

| Root | Nonconstant columns | Rank including constants |
|---|---|---:|
| \(0\) | \(D,v-4,v+2,F,v,G\) | 9 |
| \(P\) | \(D,v-4,v+2,F,H,v-6,3v+4\) | 10 |
| \(Q\) | \(D,v,G,H,v-6,3v+4\) | 9 |

The certificate gives full-rank matrices of ordinary Legendre symbols. Their values independently exclude every forbidden squarefree product. The roots remain distinct. The root ratio is nonconstant, so the split curve is nonisotrivial and the specialization theorem applies. [Gusić and Tadić, *Injectivity of the specialization homomorphism of elliptic curves*](https://arxiv.org/abs/1211.3851)

## The specialized rational group

At \(v=-7\), translate the least root to zero, then divide the abscissae by 9 and the ordinates by 27. The model has roots \(0,p,q\) with \(p=25189230,\ q=41751762\). The three specialized generators are
\[
(8472741,-68654620323),\quad (5310162,-62022692160),\quad
(41755120,-1524061880).
\]

Split two-descent uses the real place and finite support \(2,3,5,7,11,13,17,23,37,73,2063\). Two global square classes have 24 sign/prime coordinates in total. The local restrictions have rank 19, leaving a Selmer group of size 32 and a free-rank upper bound of three. Each local image has its full required dimension. The certificate supplies explicit local abscissae or torsion points. At a finite place a rational abscissa represents a local point when its three nonzero translated factors have square product in the local field. The independent check counts admissible global classes and verifies every local witness.

The two torsion columns and all three point columns have independent rational square classes by five Legendre-character witnesses. Therefore the rank is exactly three and the subgroup index is odd.

## Finite index and all odd primes

For any nontorsion point \(R\), write \(x(2R)=n/d^2\) in lowest terms. The three integers \(n,n-pd^2,n-qd^2\) are squares. The earlier duplication estimate is
\[
n^3\le \exp(24\widehat h(R)) Kq^2/(q-p)^2.
\]
Here we can take \(K=2^6 3^4 37^6 73^4=377717214024356613696\). For a primitive abscissa \(A/B\), the duplication forms are
\(\mathcal F=(A^2-pq B^2)^2\) and \(\mathcal G=4AB(A-pB)(A-qB)\). If a prime divides \(B\), then \(\mathcal F\) is a unit there. Integer root translations preserve the gcd of the two forms by subtracting a multiple of \(\mathcal G\) from the numerator. [Duplication estimate and earlier local bounds](../nineteen-four-input-classes/README.md)

At 2, translate to the root \(p\). The two nonzero root differences have valuations 1 and 2, so their product has odd valuation 3, bounding the valuation of \(\mathcal F\) by 6. At 37 the same argument works at the unshifted root. At 3 both root valuations are 1 and their reduced unit residues are 1 and 2, so the product of the units is a nonsquare; \(\mathcal F\) has valuation at most 4. At 73 translate to \(p\). The differences have valuations 0 and 2. A translated numerator of valuation 1 gives valuation 2 in \(\mathcal G\); all other valuations bound \(\mathcal F\) by 4. At every other bad prime just one pair collides to depth one. A double cannot reduce to that common root, because its two associated square numerators would then be divisible by the prime square although their difference has valuation one. Good primes contribute no common factor.

For \(\widehat h(R)\le1\), use \(\exp(24)<2^{35}\). This gives \(n\le43528221936\) and \(d\le32\). Write \(b^2=n-pd^2,\ c^2=n-qd^2\). Enumerating 4,500 factor pairs of \((b-c)(b+c)=(q-p)d^2\), with parity, numerator-square and coprimality checks, leaves only \(n=203718529,d=2\). Six exact doublings certify its canonical height above \(7.230644\), contradicting \(\widehat h(2R)\le4\). Thus the full free lattice has minimum squared length greater than one.

Six doublings bound the three diagonal generator heights by \(1.816,2.788,2.898\). Hadamard's bound gives subgroup covolume below 3.84. Disjoint radius-\(1/2\) balls give the full lattice covolume at least \(\pi/6\), hence its subgroup index is below 8. Independent finite-field characters rule out divisibility by 3, 5 and 7. The reduction primes for those three ranks are respectively \((53,89,109)\), \((31,53,109)\) and \((47,61,89)\). The good reduction counts 40, 60 and 84 at 31, 53 and 89 bound rational torsion by four. The three points and the displayed full rational two-torsion therefore generate the specialized group. The specialization image already contains them all, proving surjectivity and the claimed isomorphism.

## Reproduction

~~~sh
node verify.mjs
node verify-independent.mjs
~~~

Both standalone program bodies were exercised in cloud V8. The native Node file-loading entrypoints await a native runtime.
