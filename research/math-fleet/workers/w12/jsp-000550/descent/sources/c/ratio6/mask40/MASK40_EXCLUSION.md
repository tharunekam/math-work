# Coefficient six, exclusion of root class 40

Let \(F(x)=x(x^2-1)(x^2-4)\). Among positive five-term intervals with earlier center \(x\ge3\), later center \(y>x\), equal LCM and \(F(y)=6F(x)\), the root-field squareclass numbered 40 below is impossible. The proof works at every height. Classes 0, 3 and 43 survive this test. The overlapping centers \((3,4)\) have class 43.

Write \(t=y/x\). Dividing the center equation by \(x\) gives a quadratic in \(x^2\) with coefficients \(t^5-6,-5(t^3-6),4(t-6)\). Its signed discriminant point and monic model are
\[
 z=2(t^5-6)x^2-5(t^3-6),\quad z^2=D(t)=9t^6+96t^5-300t^3+96t+324,
 \quad T=3t,\ W=9z,\ H(T)=81D(T/3).
\]
Let \(O_\pm\) be the infinities with \(z/t^3\to\pm3\). We use the Jacobian class of the actual signed point minus \(O_+\).

## Rational Jacobian and its generators

The reduced sextic field is defined by \(u^6-2u^5-25u^4-60u^3-65u^2+254u+1577\) with \(\theta=-(u+1)^2/2\) a root of \(H\). Its signature is \((2,2)\), discriminant \(1094479200000\), and fully certified class number one. Above the prime divisors of the polynomial discriminant, \(S=\{2,3,5,7,71,2141\}\), there are 16 finite places. The \(S\)-unit squareclasses have dimension 20. Their norm has rank six, and the seven rational scalar classes (including the sign) are independent in its kernel. This gives a seven-dimensional ambient space for the fake 2-Selmer group. The seven basis columns in ordered field-unit coordinates are 6, 10, 18, 384, 512, 1024 and 6144. Masks encode these columns from the low bit upward. Outside \(S\) the curve is good and the sextic algebra unramified. Rational scalars remove the common valuation parity, and class number one supplies an \(S\)-unit modulo squares. These are the monic even-degree descent conditions in Poonen–Schaefer, Propositions 12.5–12.8 and 13.1. [Poonen–Schaefer, *Explicit descent for Jacobians of cyclic covers of the projective line*](https://math.mit.edu/~poonen/papers/descent.pdf)

At three the completion degrees are 2, 1, 1 and 2. The two quadratic orbits and the pair of rational branch roots give the three nonzero local two-torsion elements. The local Jacobian modulo two therefore has dimension two. Evaluation at \(T=-30,-24\) produces two independent local classes modulo rational scalars. The code also checks that their ordinates exist locally. Their span is thus the entire local fake image. Its global inverse image has 32 elements.

Use the five points \((t,z)=(-1,21),(1,15),(-2,6),(2,42),(-1/2,141/8)\), subtracting \(O_+\) from each. Call them \(G_1,\ldots,G_5\) and put \(G_6=O_--O_+\). Their first five fake masks are 21, 2, 58, 5 and 57, independent and spanning all 32 candidates. The scalars and explicit field square roots in rank.txt certify the evaluations. Evaluation at the monic infinity is one. Factor types at 11, 13 and 131 are (6), (1,5) and (1,2,3). They imply transitivity, primitivity using the 5-cycle, and a transposition by cubing the third element. The conjugates of the transposition generate the full symmetric group because their edge graph is connected by primitivity. This group stabilizes no pair of branch roots or unordered odd bipartition. Hence \(J(\mathbb Q)[2]=0\) and no rational theta characteristic exists. By Poonen–Schaefer Theorems 11.3 and 13.2, the true-to-fake kernel on both the rational group modulo two and its 2-Selmer group has dimension one and is represented by \(G_6\). The rational infinities give all degree-one divisor hypotheses. It follows that the rational rank and true 2-Selmer dimension are six, with trivial \(\Sha[2]\). The six classes generate the quotient modulo four regardless of odd index.

The valuations of the product/LCM ratio of a block at two, according as its center is odd, divisible by four, or two modulo four, are 1, 2 and 3. At three they are zero or one according as the center is divisible by three or a unit. For the target, later minus earlier equals one at both primes. In particular \(3\mid x\) and \(3\nmid y\). Enumerating the scale and the primitive slope in the two projective charts modulo \(2^7,3^4,5^2\) leaves the necessary masks 0, 3, 40 and 43. A field place constrains a chart only when the valuation of the perturbation strictly exceeds that of the element plus twice that of 2. This keeps all possible lifts. Mask 40 has generator coefficient parity
\[
 (m_1,m_2,m_3,m_4,m_5)=(1,1,1,1,0)\pmod2,
\]
as follows by xoring the independent masks. The sixth coefficient is free.

## Specialization at three

Over \(\pi^2=3\) put \(a=z/\pi\). The special fiber is \(a^2=2t(t^2-1)^2\). Its normalization is rational and its nodes have thickness two. At both \(r=\pm1\) we have \((D/3)(r)\equiv3\pmod9\), its derivative vanishes modulo three, and the quadratic coefficient in the expansion about \(r\) is \(2r\bmod3\). The exceptional conic after blowing up is \(v^2=1+2ru^2\) for \(u=(t-r)/\pi, v=z/3\). Both infinities specialize to one smooth point of the reciprocal chart, whose derivative in its reciprocal abscissa is 2 modulo three. Since \(v_3(t)<0\), the target specializes to this same point.

The dual graph has two loops of length two. Each exceptional component gives an independent component vector of order two. The double of the class of \((0,v_0)\) on one exceptional conic minus \(O_+\) specializes to its difference with its hyperelliptic conjugate. In the conic coordinate \(s=v+\sqrt{2r}\,u\), the function \((s-v_0)/(s+v_0)\) gives attachment ratio \(-1\) on that loop and one on the other. Thus these two classes have independent doubles and order four, and opposite ordinates give negatives. The two residue tori have orders two and four, so the full special group has 2-power order. The rational local 2-primary quotient has dimension two modulo two as above, and the reduction kernel is pro-3. The two independent component vectors generate the reduction modulo doubling because every double has trivial component vector. Consequently they generate the full rational reduction, of exponent four. The signed residues of \(G_1,\ldots,G_6\) are respectively \(u,v,v,-u,-v,0\) in these independent cyclic factors. A target therefore requires
\[
 m_1=m_4,\qquad m_2+m_3=m_5\pmod4.
\]
[Raynaud component-group theorem, Amini et al., Theorem 8.2](https://link.springer.com/article/10.1186/s40687-014-0019-0)

## Bad reduction at seven

The reduction of \(D\) has one double root at \(-1\); all remaining geometric roots are simple. The discriminant has valuation two. This gives a thickness-two node: Hensel-separate the colliding monic quadratic from the other factors and complete its square about the midpoint. Its discriminant has valuation two. The unit factor admits a square root after an unramified extension splitting the two tangents. The normalized elliptic quartic is \(2t^4+t^3+3t^2+t+2\) modulo seven. Its value at the node is nonsquare. The normalization has 12 residue-field points including the two infinities. The nonsplit torus has order eight, and the geometric component group of one loop of length two has order two. The rational reduction order divides 192. Multiplication by three projects to its 2-primary subgroup up to automorphism there. The six computed images generate 64 distinct elements, attaining the 2-primary upper bound.

We perform group arithmetic over \(\mathbb Q_7\) on the smooth generic fiber, using \(s=1/(t-5)\). The reference degree-two divisor has two sections with abscissas close to 0 and 1 and ordinate residues 18 and 15. Both specialize to distinct smooth nonbranch points. The invariant differentials \(dt/z,t\,dt/z\) have independent evaluations there, so the degree-two Abel map is étale at the reference divisor, which is nonspecial because the abscissas differ. Consequently two classes have equal specialization exactly when their difference translated by the reference has all four reference Mumford coordinates modulo seven. For a difference reducing to zero, the reference disk supplies this lift by étaleness; its generic effective representative is unique by nonspeciality. The reverse implication follows by reducing the two smooth sections. This test applies across all components through subtraction over the local field. The script takes 350-digit input and checks the retained output precision on every comparison.

For the first two projected generators \(a,b\) the relations are \(16a=0,4b=4a\), with all 64 distinct forms \(ia+jb\) for \(0\le i<16,0\le j<4\). Modulo four the index \(i+16j\) therefore gives \((i\bmod4,j\bmod4)\). The images of \(G_1,\ldots,G_6\) after multiplication by three and specialization in this quotient are
\[
 (1,0),(0,1),(2,1),(0,2),(2,1),(0,0).
\]

For each primitive local chart \((x,y)=k(u,v)\), enumerate every square \(k^2\bmod49\) satisfying the divided quartic in \(k\). The signed ordinate is \(2(v^5-6u^5)k^2-5(v^3-6u^3)\). At a smooth point the reduction determines specialization. At the node retain both coordinates modulo 49 and require \(D(t)-z^2\equiv0\pmod{343}\), necessary throughout this residue because both first derivatives vanish modulo seven. One blowup resolves the thickness-two node, so these coordinates determine its specialization. Each retained cylinder has a verified local curve lift. All four resolved nodal cells and both reciprocal infinity cells appear in seventh.txt. The 14 signed cells give
\[
 \{(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(2,2),(2,3),(3,0)\}.
\]
For mask 40 the first coordinate \(m_1+2m_3+2m_5\) is odd. The second is \(m_2+m_3+2m_4+m_5=2(m_4+m_5)=2\bmod4\) by the ternary condition and parity. No listed element has these coordinates, which proves the exclusion.

The overlap has \(t=4/3,z=-14\), mask 43 and node cell \((34,35)\bmod49\). The zero-product grid \((0,2)\) gives positive infinity in the reciprocal chart, mask 0. Both retain compatible images. There are 32 surviving vectors per mask for 0, 3 and 43. A surviving vector records local conditions only.

## Replay

Use Python 3 and PARI/GP 2.17.2 in this directory.

    sha256sum -c DEPENDENCIES.sha256
    sha256sum -c MANIFEST.sha256
    python3 replay.py --gp /path/to/gp | cmp - receipt.json

The three older source dependencies are listed in DEPENDENCIES.sha256. The replay certifies the sextic BNF and generator squareclasses, both projective LCM charts, signed local specializations and the finite intersection.
