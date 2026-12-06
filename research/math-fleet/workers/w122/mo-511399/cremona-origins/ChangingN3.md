# All positive inputs for the third varying-parameter curve

For \((a,b,c)=(1,107,588539923627)\), the following are all the positive integers \(x\) for which \((1+ax)(1+bx)(1+cx)\) is a square.

| \(x\) | Positive square root |
|---:|---:|
| 63 | 3,999,839,824 |
| 99 | 7,856,616,340 |
| 317 | 44,859,980,160 |
| 5,500,373,117 | 3,237,189,174,199,183,935,360 |

This is \(n=3\) in the [varying-parameter construction](../b18-unit/ChangingFamily.md). All four marks appeared in the [earlier search](../projective-grids/free-chebyshev-receipt.json), whose whole-fiber attempt stopped at its continued-fraction period limit. The certificate establishes completeness over all positive inputs. The [second family member](ChangingN2.md) also has exactly four positive inputs, and the [first](../sadowski-special-fibers/PublishedExamples.md) has five.

## The 60 sequences

Write \(1+a_i x=d_i y_i^2\) with positive squarefree \(d_i\). Every prime in \(d_i\) divides some other factor, hence divides a coefficient difference. The prime supports of \(b-1,c-1,c-b\) are \(\{2,53\}\), \(\{2,3,19,107,48248887\}\) and \(\{2,5,103,3371,5297\}\). Enumerate the squarefree divisors on the first two supports appropriate to \(d_1,d_2\) and require \(d_3=d_1d_2/\gcd(d_1,d_2)^2\) to lie on its support. Testing all three equations at a common residue modulo small prime powers and the small support primes leaves 28 triples. [Square classes and modular tests](changing-n3-certificate.json)

For 24 classes take \(U=107x+54,\ D=107d_3,\ K=53,\ V=\sqrt{(1+x)(1+107x)/d_3}\). Then \(U^2-DV^2=K^2\). For the remaining four, \(d_1=5500373118\). Use \(U=bcx+(b+c)/2,\ D=bc\,d_1,\ K=(c-b)/2,\ V=\sqrt{(1+bx)(1+cx)/d_1}\). This field has a norm-one unit \(1177079847253+2\sqrt{346379241702286452911502}\).

The [generalized Pell reduction](ChangingN2.md) gives a unique seed in \([K,K\epsilon)\) on each positive sequence, with \(\epsilon=P+Q\sqrt D\) a positive norm-one unit. For \(g=\gcd(u,v)\) on a seed with \(v>0\), put \(m=(K/g)^2\). With \(z^2\equiv D\bmod m\) and \(u/g\equiv z(v/g)\bmod m\), Legendre's criterion gives the reduced fraction \(((u-zv)/(gm))/(v/g)\) among the convergents of \((\sqrt D-z)/m\). The [existing exact enumerator](../projective-grids/balanced-pell-orbits.mjs) covers 26 classes. The following computation handles the other two using only residues of the units and seeds. Altogether the classes produce 60 sequences.

## Computing the long periods modulo the test primes

The difficult values of \(D\) are \(184369805846167966\) and \(360811710040950709462\). The lengths through the positive norm-one units are respectively 75,733,752 and 374,239,282. For \(K=53\), the possible gcds are \(1\) and \(53\). The latter contributes exactly the principal seed \((53,0)\). In a primitive congruence line \(m=53^2\), any two positive solutions on the same root \(z\) differ by a unit of norm one. Indeed, their quotient has integral coefficients since both \(u_1u_2-Dv_1v_2\) and \(u_2v_1-u_1v_2\) are divisible by \(m\). Multiplication by a norm-one unit preserves the line. Consequently the first positive solution on a line, in order of increasing denominator \(v\), is its reduced seed. For these two \(D\) one has \(\sqrt D>m\); all convergents used here have positive reconstructed \(u\).

For the continued fraction of \((\sqrt D-z)/m\), start with \(p_0=-z,q_0=m\) and set
\[
 a_j=\left\lfloor(p_j+\sqrt D)/q_j\right\rfloor,\qquad
 p_{j+1}=a_jq_j-p_j,\qquad q_{j+1}=(D-p_{j+1}^2)/q_j.
\]
If \(A_j/C_j\) is the corresponding convergent, the determinant identity gives
\((mA_j+zC_j)^2-D C_j^2=(-1)^{j+1} m q_{j+1}\).
Thus a primitive seed occurs exactly when \(q_{j+1}=(-1)^{j+1}\). If a complete quotient with its parity repeats, the subsequent denominators and parities repeat. For the first difficult class both roots give primitive solutions. For the second neither does. With the principal seeds these classes contribute three and one sequences.

The replay computes the partial-quotient matrices modulo the least common multiple of the required residue moduli. It uses the equivalent integer recurrence \(q_{j+1}=q_{j-1}+a_j(p_{j-1}-p_{j+1})\) after the first exact step. Here \(p_j\) and the positive \(q_j\) are bounded in absolute value by \(2\sqrt D+m\), and \(a_j(p_{j-1}-p_{j+1})=q_{j+1}-q_{j-1}\). These integers fit exactly in a binary64 mantissa. The floor of the positive rational \((p_j+\lfloor\sqrt D\rfloor)/q_j\) is exact as well, since its numerator is much smaller than \(2^{52}\). The matrix blocks are accumulated below \(2^{49}\) and reduced with exact integer arithmetic. The certificate generator used conjugation for the second primitive root. The replay enumerates both roots independently. [Compact continued-fraction verifier](compact-pell-residues.mjs)

## A height bound and the final sieve

Set \(S=b+c+bc=63562311751823,\ X=9bcx+3S,\ Y=27bcy\). The integral equation has the form \(Y^2=X^3+AX+B\) with
\[
 A=-106082452942980566662029044268,\qquad
 B=13294873452138263511721292681951499023485392.
\]
Here \(0<\Delta=-4A^3-27B^2<3\cdot10^{84}\). In the [Hajdu–Herendi bound](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2) used for the second curve, \(\log\Delta<195,\ c_1<10^{52},\ c_2<10^{64}\). Hence \(\log\max(|X|,|Y|)<10^{172}\). In both coordinate systems \(U+V\sqrt D\le2U<X\), and \(\epsilon>e\), giving \(0\le j<10^{172}\) for every possible Pell index.

Sieve first modulo the index modulus 720720 by iterating each seed's residue pair through its exact finite cycle. This empties 52 of the 60 sequences. The other eight have only residue representatives \(0,1,-1\). For each of them, 84 lifting steps retain only the same representatives. Across all sequences the lifts use 4,945 prime tests and reach a 183-digit modulus. The height bound forces a nonnegative index to equal 0 or 1 wherever those representatives survive. Direct substitution gives the table and the control \(x=0,y=1\).

~~~sh
node complete-changing-n3.mjs
~~~

[Replay](complete-changing-n3.mjs) · [Shared square-class and modular verifier](changing-fiber-verify.mjs) · [Exact certificate](changing-n3-certificate.json)
