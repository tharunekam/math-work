# The sharp one-input bound for integral Edwards pairs

Fix 0<d=p/q<1 in lowest terms and use the split quotient with normalized roots 0,p,q. Among every integral pair (u,v) with u,v≥2 on u²+v²=1+d u²v², their images and their independent rational two-torsion translates supply at most one distinct positive target input on any positive integral chart. The bound is attained in infinitely many distinct parameters. Other points of the Mordell–Weil group can produce further inputs. The explicit chart (3,4,29587) has three, with exactly these three through 10⁵⁰⁰.

## Abscissa and denominator bounds

Write H=h/k>q in lowest terms for the origin of a positive chart, and set A=h, B=h−pk, C=h−qk and L=lcm(A,B,C). A positive integral input at abscissa Z has kZ−h≥L. The common step can be an integral multiple of L without weakening this inequality. Since gcd(h,h−pk)=gcd(h,p)≤p, we have L≥h(h−pk)/p. Consequently Z≥H+kH(H−p)/p≥H²/p>q²/p.

Put s=q/p. The integral source pair yields bounded-component abscissas q/u² and q/v², and identity-component abscissas p u² and p v² after translation. These follow from addition of the branch points on the split cubic. If p v² can give a positive target input, then v>s. The Edwards equation gives (u²−s)(v²−s)=s(s−1). Thus s<u²<s+1. There is at most one integer square in this open interval, and that square determines the positive v uniquely. This proves the bound across the entire integral source, independently of its rank and number of pairs.

For rational pairs with the smaller companions in lowest terms of denominator at most B≥2, all such companions lie between √s and √(s+1). Two different rationals of denominator at most B differ by at least 1/[B(B−1)]. Thus their number is at most ceil(B(B−1)/(√s+√(s+1))). On one chart, successive distinct eligible squared coordinates differ by at least L/(pk)>s(s−1). In increasing order the j-th larger coordinate satisfies vⱼ²−s>j s(s−1), so its companion satisfies 0<uⱼ²−s<1/j.

## Recognition on the target and sharpness

In a positive target chart a<b<c the normalization takes the abscissa proportional to x+1/a, with p proportional to 1/a−1/b and q proportional to 1/a−1/c. Put D=b−a. At a positive integral solution, the direct integral Edwards lift is recognized by the two square conditions

    v² = b(1+ax)/D,       u² = (c−a)(1+bx)/(D(1+cx)).

Indeed d=cD/[b(c−a)], and substitution gives the Edwards equation and Z=p v². Define m=b−u²D. Expanding gives (1+mx)(1+cx)=(1+ax)(1+bx). In particular the integer m is nonnegative. The target product equals the integer square [(1+ax)(1+bx)]² divided by 1+mx. It is a square if and only if 1+mx is a square. Conversely choose u≥2, D≥1, m≥0 and x≥1. Put a=m+(u²−1)D, b=m+u²D and c=a+u²D(1+ax)/(1+mx). If c is integral, b(1+ax)/D is an integer square and 1+mx is a square, these formulas give the integral direct mark and a positive target input. The split-curve twist is also correct: b(c−a)=[uDv]²/(1+mx).

For m=0 the primitive family is a=r²−1, b=r², c=r²t²+r²−1 and x=(t²−1)/(r²−1), where r,t≥2 and r²−1 divides t²−1. Taking D>1 scales this triple by D and divides x by D when integral. The integral Edwards coordinates are r,rt and their parameter is d=c/(r⁴t²). The displayed product identity with m=0 verifies x at once. Fixing r=2 and taking t≡1 modulo 3 gives infinitely many distinct parameters. At r=t=2 the pair (2,4) gives d=19/64 and Z=304. The origin h/k=76 and step L=228 give (3,4,19), x=1 and square root 20.

At r=2, t=86 the target coefficients are 3,4,29587. The direct input is 2465. Two further inputs are 14 and 702. Their square roots, in increasing input order, are 31863, 11087335 and 72931956. More generally, taking t=(w²+3)/2 for any odd w≥5 coprime to 3 gives two different positive inputs at (3,4,w⁴+6w²+12). They are (w²−1)/12 and (w²+1)(w²+5)/12. Substitution gives the square root (w²+3)(w²+2)w/12 at the first input. The second is the designated input of the pencil.

## A complete finite Pell census

The census uses every 2≤r≤36 and 2≤t≤15000 with integral designated input. All 44,625 resulting triples were tested for every positive x≤10¹². Each designated input lies inside that bound.

| Positive inputs | Number of triples |
|---:|---:|
| 1 | 44,469 |
| 2 | 155 |
| 3 | 1 |
| 4 or more | 0 |

The factors 1+ax and 1+bx are coprime because b−a=1. If their product has squarefree part e and the cubic product is a square, then every prime of e divides (c−a)(c−b). Here c−a=(rt)² and c−b=(rt−1)(rt+1). Each such e can therefore be listed. Writing (1+ax)(1+bx)=e U² gives

    (2abx+a+b)² − ab e (2U)² = 1.

For nonsquare positive integer N, every positive solution of P²−NQ²=1 has P+Q√N a positive integral power of the least unit >1 in Z[√N] with norm +1. Division by that least unit leaves an element of Z[√N] of norm one, proving this assertion by descent. The least unit occurs among the ordinary continued-fraction convergents to √N. Indeed |P/Q−√N|=1/[Q²(P/Q+√N)]<1/(2Q²) for a positive norm-one solution, so Legendre’s criterion applies. Convergent numerators are nondecreasing and eventually strictly increasing. Once the numerator exceeds 2ab·bound+a+b, every subsequent one exceeds it. If N is square, factoring (P−√N Q)(P+√N Q)=1 gives only Q=0, P=1 in nonnegative integers. This cannot yield positive x.

The native verifier uses the squarefree part of ab e as N. It thereby includes every required unit, with possible additional traces. For an integral trace yielding x, the identity (2abx+a+b)²−1=4ab(1+ax)(1+bx) recovers the square class e exactly. It checks that (1+cx)/e is an integer square. The independent Python calculation retains N=ab e and checks the full integer cubic product directly.

The native pass considered 14,107,672 classes and 4,406,007 bounded fundamental units. It tested 624,435 congruent traces. A second replay extends all 156 multiple-input cases to x≤10¹⁰⁰. Across 30,904 classes it tests 29,085 congruent traces and gives the same lists. For (3,4,29587) all 32 classes were also checked through 10⁵⁰⁰. There were 690 retained traces and the same three answers.

Compile `c++ -O3 -std=c++17 scan.cpp -o scan`, then run `./scan 2 36 15000 1000000000000`. Its HIT lines identify all 156 multiple-input triples. The last DONE line gives the totals. The certificate records separate ranges 2, 3, 4–7 and 8–36. Run `python verify.py` with SymPy for the independent longer checks, and `python generic.py` for the symbolic abscissas in [the generic pencil proof](GenericSections.md).
