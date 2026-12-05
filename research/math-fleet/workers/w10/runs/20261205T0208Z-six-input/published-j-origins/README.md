# Integral marks on the twelve published five-mark branch configurations

## Results

The twelve primitive triples in Dujella’s December 3 list and Sadowski’s displayed large specialization have twelve distinct \(j\)-invariants. All sixty known input–ordinate pairs were checked by direct substitution. Across all twelve \(j\)-invariants, **11,761 primitive models** have smallest slope at most 1,024. Exact generalized Pell projections through \(x=10^{100}\) give 11,724 with no mark, 25 with one, and exactly the twelve published sources with five. All projections finished. No sixth was found.

An additional search has **no bound on any slope**. Every primitive model in these classes having a slope coprime to both other slopes is one of 15,978 explicitly enumerated triples. Their smallest slopes reach 47,037,700,717,899 and their largest slopes reach 2,212,526,963,676,509,120,080,622,800. Each was tested through \(x=32768\). All 75 pairwise-coprime models and every model in this stratum with such a small mark were also projected through \(10^{100}\), comprising 81 distinct deep projections. Only the twelve original models had multiple marks in those projections.

Together the two domains contain 27,151 distinct primitive triples; 26,980 are genuine quadratic twists of the corresponding published curve. Sixteen genuine twists yielded a positive mark in the deep projections. For example \((935,4224,52649)\) gives ordinate 456300 at \(x=1\), and \((73,2232,69161)\) gives 1968000 at \(x=7\). Each had exactly one mark through \(10^{100}\).

## Why the all-height coefficient list is finite

Write \(0<a<b<c\) and let the reduced ratio \(B/C=c(b-a)/(b(c-a))\) encode the three finite roots of the normalized cubic. Both \(B/C\) and \(1-B/C\) are considered for each source. Put \(D=C-B\), \(m=\gcd(a,b)\), \(n=\gcd(a,c)\), \(p=\gcd(b,c)\). Primitivity makes \(m,n,p\) pairwise coprime. There are positive integers \(A,U,V\) with

$$
a=A mn,\qquad b=U mp,\qquad c=V np .
$$

Then
$$
\frac BC=\frac{V(pU-nA)}{U(pV-mA)},\qquad
\frac DC=\frac{A(nV-mU)}{U(pV-mA)} .
$$
Since \(\gcd(mA,pV)=\gcd(nA,pU)=\gcd(mU,nV)=1\), reducing these fractions preserves the indicated factors and gives \(V\mid B,\ U\mid C,\ A\mid D\). Cross multiplication gives the linear condition
$$
(C/U)n-(B/V)m=(D/A)p.
$$
If one coefficient is coprime to both others, at least two of \(m,n,p\) are 1. For each choice of \(A\mid D,U\mid C,V\mid B\), fixing these two labels determines the third. The search verifies positivity, ordering, gcds and the original branch ratio after reconstruction. A separate verifier substitutes each of \((hA,hU,V),(hA,U,hV),(A,hU,hV)\) directly into the branch ratio, solves for \(h\), and recovers the identical list.

For unrestricted primitive models with \(a\le1024\), the original bounded least-slope divisor proof in `../fixed-j-origin/README.md` applies. The implementation iterates narrow \(b\)-intervals directly and meets two groups of divisors under the exact congruence \(d\equiv Ca\bmod D\) in wide intervals. A separate C++ implementation enumerates all \(A,m,n\) with \(A mn\le1024\), all \(U\mid C,V\mid B\), and solves the displayed linear equation for \(p\).

## All-height distinguished sections

Let \(R=(0,1)\), and let \(T_z\) be the 2-torsion point at \(-1/z\). For the distinct slopes \(z,u,v\), the addition formula gives \(x(R+T_z)=(z-u-v)/(uv)\). This can be positive only for \(z=c\). If it equals an integer \(q>0\), then \(c=a+b+qab\). For \(r=b/a\) and \(d=Ca-Db>0\) the branch-ratio equation gives \(Dr-C/r=qd\), a positive integer. Thus \(h=Dr\) is a rational root of the monic integral polynomial \(h^2-qd\,h-CD\). Hence \(h\) is integral, \(h\mid CD\), and \(\sqrt{CD}<h<C\). Each such \(h\) determines \(r\), hence one primitive triple; integrality of \(q\) and the full ordinate are checked. A second implementation uses \((s-qd)(s+qd)=4CD\). Exactly eleven regular marks occur at any primitive slope height, all on their published source triples. The remaining original is \((1,10,1407)\).

The doubling formula gives \(x(2R)=((a+b+c)^2-4(ab+ac+bc))/(4abc)\). A prime dividing two slopes cannot divide the third under primitivity, so the numerator is nonzero modulo that prime. Integrality forces the slopes to be pairwise coprime. The exhaustive 75-model test finds no positive integral \(x(2R)\).

For the translated double, using \(x(2R)+1/z=(z-u-v)^2/(4abc)\) in the usual two-torsion addition formula gives
$$
x(2R+T_z)=\frac{4(z-u)(z-v)-(z-u-v)^2}{z(z-u-v)^2}.
$$
If \(z=u+v\), the point is at infinity. Otherwise integrality implies \(z\mid(u-v)^2\), since the numerator is \(-(u-v)^2\bmod z\). A prime dividing \(z,u\) would divide \(v\), contradicting primitivity. Thus \(z\) is coprime to both other slopes, and every possible example is included in the finite 15,978-model stratum. All 47,934 translated slots were checked with exact integer division. None gives a positive integral input. Negating a point preserves its abscissa. These statements classify the indicated sections over all heights; other points can produce marks.

## Probability-free checks and prior overlap

The source table is `../published/table.json` (SHA-256 `f849219be4fed6abbbd1acce7ef7c2229bff599128cdf996452d6712b3c4d7a3`). The predecessor Campbell computation has manifest SHA-256 `89419e1559725f42341e2e3961d8af8e6be04bee90dd3b94e93194583c0f1f51`. Its \((1,5,26)\) branch class is reused wherever the old Pell bound suffices, and newly projected on the remaining 513-to-1,024 range. The other eleven branch classes are disjoint from its six \(j\)-invariants. The Pell arithmetic and prior projections come from the same pinned W10 sources as that packet.

The Python square-residue screen uses exact integer square roots. An independent C++ program using GMP checked every \(1\le x\le32768\) on the 23,076 distinct models from the eleven new bounded classes and the all-height singly shared stratum. Its entire set of detected marks agrees. Every ordinate in each deep Pell result also satisfies the original equation. The data only bound \(x\) as stated. Primitive models with two or more nontrivial pairwise gcds and smallest slope above 1,024 remain outside the two general coefficient censuses.
