# Independent review of the length-five \(4/3\) descent

A collision with product ratio \(4/3\) must yield an \(L\)-point on one specific elliptic curve over a sextic number field. Its direction must be rational. I independently reproduced the global squareclass calculation and isolated the same single twist with five residue disks. The known direction \(18/17\) gives a point on it and an overlapping pair of intervals. Determining every admissible rational direction remains open.

## The norm and its denominator

Let \(F(z)=z(z^2-1)(z^2-4)\), \(t=y/x=p/q\) in lowest terms with \(q>0\), and \(w=x^2\). The condition \(3F(y)=4F(x)\) gives
\[
(3t^5-4)w^2-5(3t^3-4)w+4(3t-4)=0 .
\]
Its discriminant times \(q^6\) is the integer
\[
D_h=81p^6+192p^5q-600p^3q^3+192pq^5+144q^6 .
\]
The quadratic equation implies \(D_h=Z^2\) for an integer \(Z\), since \(q^6\) is a square and an integer which is a rational square is an integer square. Direct expansion gives \(9D_h=A^2+5B^2\), with
\[
A=27p^3+32p^2q-56pq^2-4q^3,\qquad B=20p^2q-8pq^2-16q^3 .
\]

Put \(K=\mathbb Q(s)\), \(s^2=-5\), and \(H(T)=27^2(A(T/27,1)+sB(T/27,1))\). This is a monic integral cubic. If \(v_{\mathfrak p}(T)<0\), its leading term has strictly smallest valuation, hence \(v_{\mathfrak p}(H(T))=3v_{\mathfrak p}(T)\). The same applies to \(\bar H\). There is an actual rational point exhibiting the issue. At \((p,q)=(18,17)\) one has \((A,B,3|Z|)=(22756,-10064,32004)\). At every prime over 17 in \(K\) or \(L\), \(T=486/17\) has valuation \(-1\), and both cubic factors have valuation \(-3\). Their product is a square. Thus the cubic value has odd valuation at a prime outside the proposed support. Passing from the homogeneous cubic \(\gamma=A+sB\) to the affine \(H(27p/q)=27^2\gamma/q^3\) explains the extra denominator class.

### The integral restriction \(d\mid30\)

Set \(s_0=3|Z|\) and \(F_\pm=2(s_0\pm A)\). Since \(B=4q(5p^2-2pq-4q^2)\) is nonzero for a finite rational direction (the quadratic has discriminant 84), \(s_0>|A|\) and both factors are positive. Their product is \(20B^2\). If a prime \(\ell>5\) divides both, it divides \(A,s_0,B\). If \(\ell\mid q\), primitivity gives \(A\equiv27p^3\not\equiv0\bmod\ell\). Otherwise put \(u=p/q\bmod\ell\). The identity
\[
(80u+108)A(u,1)-(108u^2+317u+162)B(u,1)=2160
\]
excludes a common zero modulo \(\ell\). Thus \(v_\ell(F_+)\) is even for every \(\ell>5\). Writing \(F_+=d a^2\) with \(d>0\) squarefree gives \(d\mid30\). Further, \((\gamma+s_0)^2=F_+\gamma\), so \(d\gamma=((\gamma+s_0)/a)^2\). This square root lies in \(K\) and is integral because its square is integral. At the control \(18/17\), \(F_+=109520=5\cdot148^2\). This proves the restriction for every primitive finite homogeneous direction. The affine class can also contain \([q]\).

## The quadratic and quartic factors

Independent expansion and discriminant calculation give
\[
N(T)=H(T)\bar H(T)=T^6+64T^5-145800T^3+34012224T+688747536,\quad
\operatorname{disc}(N)=-2^{34}3^{62}5^8 7^2 181 .
\]
The reduction of the unscaled sextic \(D(t)/3\) is irreducible over \(\mathbb F_{11}\); the variable scaling preserves irreducibility over \(\mathbb Q\). For a root \(\eta\) of \(H\), \(L=\mathbb Q(\eta)\) contains \(s=-A(\eta/27,1)/B(\eta/27,1)\). The denominator cannot vanish since \(A\) and \(B\) have nonzero resultant. Thus \(L=K(\eta)\) has degree six over \(\mathbb Q\). Its field discriminant is \(-2^8 3^2 5^4 181\). The prime 7 enters the polynomial discriminant, sufficient to bound the common-divisor support. The appearance of 107 in displayed rational power-basis coefficients introduces no additional prime of bad reduction in this argument.

Define \(A_2=H/(T-\eta)\) and \(B_4=(T-\eta)\bar H\). Both are monic integral, have even degrees, and satisfy \(A_2B_4=N\). Their coefficients are integral by monic division at an integral root. If \(v_\mathfrak p(T)<0\), their valuations are \(2v_\mathfrak p(T)\) and \(4v_\mathfrak p(T)\). Otherwise, outside \(S\) above \(2,3,5,7,181\), the reduction of \(N\) is separable. The factors cannot both vanish at the residue of \(T\). For a rational genus-two point \(N(27t)=(3\cdot27^2 Z/q^3)^2\), hence each factor has even valuation at each prime outside \(S\). Neither vanishes for rational \(T\) since \(N\) is irreducible. Homogenizing \(A_2,B_4\) scales by squares and preserves their classes on either rational projective chart.

The certified PARI/GP computation gives signature \((0,3)\), ordinary class group of order 2, fifteen distinct primes in \(S\), and trivial \(S\)-class group. The latter removes the \(\mathrm{Cl}(\mathcal O_{L,S})[2]\) obstruction to representing these classes by \(S\)-units. Dirichlet's \(S\)-unit theorem gives free rank \(2+15=17\). The torsion subgroup is \(\{\pm1\}\), contributing one more binary dimension. Thus there are \(2^{18}=262144\) classes to consider. The factors of a rational genus-two point share the same class because their product is a square. I also checked that the fifteen elements used as uniformizers have valuation exactly one at their respective primes.

## Local conditions and the five-disk check

The two homogeneous projective charts in the original computation cover all rational prime-adic directions, including the disk at infinity. In a disk of precision \(\ell^k\) each integral factor changes by a multiple of \(\mathfrak p^{ek}\), where \(e=v_\mathfrak p(\ell)\). When \(v(z)<ek\) the valuation and reduced unit of the nonzero factor \(z\) are fixed. At odd primes their combined parity and residue-square character gives the full local squareclass. A dyadic valuation-only test is weaker and is still a valid necessary condition. If both stabilized factors disagree the disk can be discarded. Where only one stabilizes, retaining its class for that prime can only enlarge the candidates.

I replayed all the primary calculations. An independent Gray-code enumeration of the eighteen binary generators, using the five bad-prime rows, left \(131072,2560,640,18,10\) masks successively. The additional good-prime rows leave the ten unchanged. The first stronger dyadic pass retains eight, and its positive outcomes are only necessary local tests. The collision-specific intersection below can start directly with the ten.

For five consecutive integers the defect (product divided by LCM) has \(2\)-part \(2,4,8\) according as the center is odd, \(0\bmod4\), or \(2\bmod4\). This follows by deleting the largest valuation among the even terms. Its \(3\)-part is 1 if the center is divisible by 3 and 3 otherwise, by the same argument. All larger primes have a single owner. Consequently the ratio \(4/3\) forces defects \(6\) and \(8\) respectively. Then \(x\) is coprime to 6, \(y\equiv2\bmod4\), and \(3\mid y\). In particular \(t=y/x\equiv2\bmod4\) at 2 and \(t\equiv0\bmod3\) at 3.

The supplied larger residue enumeration independently matched 128 directions modulo 512 and 33 modulo 243. A smaller independent verifier uses just \(r=2,6,10,14\bmod16\) and \(r=0\bmod3\). If \(t\equiv r\bmod\ell^k\), the change in \(T=27t\) has valuation at least \(h=e(k+v_\ell(27))\). For each factor \(G=A_2,B_4\), its value at \(T\) differs from \(z=G(27r)\) by valuation at least \(h\). At 3, \(v(z)<h\) ensures the multiplier is a square by Hensel. At 2 the sufficient bound is \(v(z)+2e<h\), since every \(1+a\) with \(v(a)>2v(2)\) is a square. A centered factor satisfying this bound must represent the candidate class locally. Every unresolved condition is retained. No recursion or assumed sufficiency enters the verifier.

| Local input | Masks retained from the ten |
| --- | --- |
| Each of the four disks modulo 16 | 32780, 65650, 197633 |
| The disk \(0\bmod3\) | 0, 99425, 163936, 197633 |
| Intersection | **197633** |

The GP verifier is `four_thirds_five_disks.gp`. With PARI/GP 2.17.2, from `lane-20261204`, run `gp -q -s 512M general/norm43_field.gp c/four_thirds_five_disks.gp`. It checks each row against the reported mask list and the intersection. Exact root extraction assigns the homogeneous \(A_2(486,17)\) to mask 197633. Thus this class may be represented without a product of eighteen large generators, by \(\delta=A_2(486,17)\).

## Elliptic model and completeness

The quartic \(\delta W^2=(T-\eta)\bar H(T)\) has four distinct branch roots and the \(L\)-point \((\eta,0)\). Write \(c_0=\bar H(\eta), c_1=\bar H'(\eta), c_2=\bar H''(\eta)/2\). Then \(c_0\ne0\), and with \(U=1/(T-\eta)\), \(V=W/(T-\eta)^2\), the quartic gives \(\delta V^2=c_0U^3+c_1U^2+c_2U+1\). The further substitution \(X=\delta c_0 U,\ Y=\delta^2 c_0 V\) gives
\[
Y^2=X^3+\delta c_1 X^2+\delta^2 c_0c_2 X+\delta^3 c_0^2.
\]
This verifies the supplied Weierstrass model and its rational-direction map \(T=\eta+\delta c_0/X\). The points at \(X=0\) correspond to the quartic at infinity and the elliptic origin corresponds to \(T=\eta\); none represents a collision of positive integer centers. The two recorded controls \(t=18/17,6\) lift exactly. The computed \(j\)-invariant has degree six, so this elliptic curve has no model over a proper subfield of \(L\).

The missing step is an exhaustive determination of points of this curve with \(T\in\mathbb Q\) in the relevant range. An elliptic Chabauty approach would need a proven sufficient rank bound (the usual condition is \(\operatorname{rank}E(L)<6\)), enough Mordell–Weil information including torsion and the relevant index/saturation bounds, and complete residue-disk and \(p\)-adic zero checks. The rank inequality alone does not enumerate the rational-coordinate points. A different exact method could also establish completeness. Each candidate must still satisfy the original quadratic with \(w=x^2\) for an integer center, \(y=tx\) integral, \(y-x\ge5\), and the LCM condition. For the control \(18/17\), write \((x,y)=(17g,18g)\). Direct factorization gives \(3F(18g)-4F(17g)=-28g(g^2-1)(383g^2-2)\). The only positive integral scale is \(g=1\), whose intervals overlap. No conclusion about all disjoint pairs follows from the present reduction.

## Reviewed sources and SHA-256 digests

All paths below are relative to the lane directory. I replayed PARI/GP 2.17.2 and compared the field, place, control, collision-place and elliptic transcripts byte for byte. I also independently enumerated the squareclasses, checked the residue directions, derived the quintic and Weierstrass identities and ran the five-disk verifier. The number-field and local computations are reproducible computer-algebra checks.

| File | SHA-256 |
| --- | --- |
| `c/four_thirds_five_disks.gp` | `9091d24ebde4a492ad46b313a1083ca4b4136e7900eca695897931f2a9800233` |
| `c/four_thirds_five_disks.txt` | `c07f89cee815f0380e4f9e4765004ada2baaf713c207942b6d00acf7bd14b98e` |
| `general/norm43_controls.gp` | `0b8c9b5bf61bd5fd823997c15aa6410bcb1bb729710827f1c3e4b07c42d93bd2` |
| `general/norm43_controls.txt` | `fb83a1a383deb474e151e4026b1fcd2333ae45695081787b41ffa99e18f8d809` |
| `general/norm43_elliptic.gp` | `7217608a7f7da361018f75d954e559f1a13a4f65b095bab1bd222b3807877f7c` |
| `general/norm43_elliptic.txt` | `bb45dd0388190d214ae65b0287f2d16d9e232396cf158107cac128bdd9c8d7aa` |
| `general/norm43_field.gp` | `d03d2a8cd34d9e461fe2f023c6036a524a436b86e26bc547ddd76638219b4d61` |
| `general/norm43_field.txt` | `7fed8aac04520d59b9e681a4568d404ea2a30c323711340b212e6aedcdb072d2` |
| `general/norm43_lcmplaces.gp` | `13af74ec6f80a1f9751c258ffc19f5af6393cac1ade7c6775fb5b3a8ce07659c` |
| `general/norm43_lcmplaces.txt` | `b4240265d8668ab05b47322016687f8d5ed86776e18e19f335b37b94296c7921` |
| `general/norm43_places.gp` | `f3bae9e0b284c6b28a52f821c3fec043bf9a09de378d9022fd6440e2af6a7303` |
| `general/norm43_places.txt` | `c47be22284bf29ee54c4f4ad66f0d088b95316a8989cd372282efab5ed756cf5` |
| `general/norm43_twist_filter.json` | `9b377e53ef88f1f4b6108b989bc2bfbd481f35ba5e382208f79f76b08586e09a` |
| `general/norm43_twist_filter.py` | `6a6b2fa032ccd287cbfff5c20be603ecb817d75e0e07459178ba4176ac987442` |
| `general/norm43_runtime.txt` | `0e61145a16272429a6f81b2c5cbb838ff82b5298d1163d255b07cf39b8ddad4c` |
| `general/NORM_4_3.md` | `1fc8132f549d6b928dd9633191fd209345e90581c2edb861d84ad6921f142c07` |
| `general/NORM43_MANIFEST.sha256` | `f8cbe5c2098edd97da3dd5fe79fcb8338d38506e3e73e889acd45cb06baa6bbe` |
