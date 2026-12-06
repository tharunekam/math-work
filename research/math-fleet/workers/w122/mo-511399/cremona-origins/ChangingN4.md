# All positive inputs for the fourth varying-parameter curve

For \((a,b,c)=(1,191,19668325563220)\) the only positive inputs for which \((1+ax)(1+bx)(1+cx)\) is a square are the following four.

| \(x\) | Positive square root |
|---:|---:|
| 120 | 80,906,568,721 |
| 168 | 133,862,761,201 |
| 569 | 832,630,029,660 |
| 102,975,526,508 | 2,025,356,180,403,335,139,835,761 |

These four marks were already known from the [varying family](../b18-unit/ChangingFamily.md). The certificate covers every input height. The [second](ChangingN2.md) and [third](ChangingN3.md) family members also have exactly four positive inputs, while the [first](../sadowski-special-fibers/PublishedExamples.md) has five.

## From 64 square classes to 322 Pell sequences

Write \(1+a_ix=d_i y_i^2\) with positive squarefree \(d_i\). Every prime in one \(d_i\) occurs in another and divides the corresponding coefficient difference. The distinct prime divisors of \(b-1,c-1,c-b\) are respectively \(\{2,5,19\}\), \(\{3,109,179,191,577,3049\}\), and \(\{11,13,17,22921,32089\}\). After common-residue tests the [certificate](changing-n4-certificate.json) has 64 triples. For the 60 classes with \(d_1\ne102975526509\), put
\[
 U=191x+96,\quad D=191d_3,\quad V=\sqrt{(1+x)(1+191x)/d_3},\quad K=95.
\]
For the four remaining classes use \(U=2bcx+b+c,\ D=bc\,d_1=c(c-1),\ V=2\sqrt{(1+bx)(1+cx)/d_1},\ K=c-b\). In both cases \(U^2-DV^2=K^2\). The latter field has the unit \(39336651126439+2\sqrt D\).

For a positive norm-one unit \(\epsilon=P+Q\sqrt D\), reduce \(U+V\sqrt D\) to a seed \(u+v\sqrt D\) in \([K,K\epsilon)\). Every candidate occurs as this seed times \(\epsilon^j,\ j\ge0\). The [generalized Pell enumerator](../projective-grids/balanced-pell-orbits.mjs) handles 44 classes by the congruence-line method explained in [the second-curve proof](ChangingN2.md). The other 20 classes satisfy \(\sqrt D>K^2\) and admit the following shorter enumeration.

## All gcds in a single continued fraction

For a nonprincipal seed set \(g=\gcd(u,v),\ H=u/g,\ C=v/g,\ m=(K/g)^2,\ t=H+C\sqrt D\). Then \(C>0\), \(H^2-DC^2=m\), and
\[
 \left|H/C-\sqrt D\right|=\frac{m}{C(H+C\sqrt D)}<\frac1{2C^2}.
\]
Thus \(H/C\) is a convergent of \(\sqrt D\). Moreover \(t<\epsilon\). Otherwise \(\beta=\epsilon\bar t=m\epsilon/t\) lies in \((\sqrt m,m]\), since \(t<\sqrt m\,\epsilon\). Its integral coefficient of \(\sqrt D\) is positive because its conjugate is \(m/\beta<\beta\). That forces \(\beta>\sqrt D>m\). Conversely, a positive convergent of norm \(m\) before the unit gives a reduced seed after multiplication by \(g\). Add \((K,0)\) separately.

Start the complete quotients of \(\sqrt D\) at \(p_0=0,q_0=1\). For the convergent \(A_j/C_j\) the determinant recurrence gives \(A_j^2-D C_j^2=(-1)^{j+1}q_{j+1}\). Before the first positive norm-one convergent, retain each positive norm \((K/g)^2\) for \(g\mid K\). The replay stores convergent matrices modulo the least common multiple of the residue moduli needed on that class. After the first exact step it updates \(q_{j+1}=q_{j-1}+a_j(p_{j-1}-p_{j+1})\). Both terms stay in the exact integer range, since each \(p_j,q_j\) is bounded by \(2\sqrt D+1\) and the product is \(q_{j+1}-q_{j-1}\). Small matrix blocks are multiplied exactly and reduced before they can overflow. [Modular continued-fraction verifier](norm-seed-residues.mjs)

The longest positive norm-one period has 1,539,130,186 steps, for \(D=901732005727359001651819\). This class has three sequences. The moduli 13, 5 and 5 eliminate them respectively. The original search also computed residues using the palindromic half-period. The replay walks the full period and checks the first positive norm-one return.

## Bounding and testing every index

Use \(S=b+c+bc=3776318508138431,\ X=9bcx+3S,\ Y=27bcy\). In the integral equation \(Y^2=X^3+AX+B\) one obtains
\[
 A=-379050851298221692831665566200107,\quad
 B=2840232796315430096528306101762115629187211169194,\quad
 0<\Delta=-4A^3-27B^2<5\cdot10^{94}.
\]
The constants of [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2) satisfy \(c_1<10^{57}\) and \(c_2<10^{71}\). Consequently \(\log\max(|X|,|Y|)<10^{182}\). In both transforms \(U+V\sqrt D\le2U<X\) and \(\epsilon>e\), so \(0\le j<10^{182}\).

Across the 64 classes there are 322 sequences. The sieve modulo the index modulus 720720 eliminates 314 and leaves representatives among \(0,1,-1\) on the others. On each of those eight sequences 87 lifting stages retain exactly the same representatives. The 5,157 prime tests give a 191-digit modulus. By the height bound, only the nonnegative representatives 0 and 1 require direct substitution. They yield the four positive entries above and the control \(x=0,y=1\). Run the [complete replay](complete-changing-n4.mjs) in this directory.

~~~sh
node complete-changing-n4.mjs
~~~
