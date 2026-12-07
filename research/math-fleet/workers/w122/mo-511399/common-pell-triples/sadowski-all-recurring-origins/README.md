# All recurring positive origins in Sadowski's rational isogeny class

Write \(C:u^2=33t^2+46t+17\), \(K=\mathbb Q(C)\), \(b=12t+7\), \(c=12t^2+19t+8\), and \(R=(3t+1)(4t+1)\). Consider rational coefficient and input formulas on \(C\) that give positive integers and a square product at infinitely many positive integral Pell parameters. Normalize coefficients to increasing order and primitive integral triples at those parameters. Among cubics with three rational roots in the \(K\)-rational isogeny class of \(y^2=(1+x)(1+bx)(1+cx)\), the complete possibilities with a recurring positive input are

| Primitive coefficients | Recurring positive inputs |
|---|---|
| \(1,b,c\) | \(t,4t+1,(21t+13-3u)/2,(21t+13+3u)/2,F\) |
| \(R,c-1,c\) | \(16c-8\) |

Here \(F=(16t^2+20t+5)(144t^3+276t^2+157t+24)\). Christopher Sadowski supplied the five inputs of the first family, recorded by Andrej Dujella in MathOverflow 511399. The table classifies fixed rational formulas. Conjugating (u) exchanges the two signed inputs and preserves the classification. An individual specialization may have additional rational points, origins and integral inputs.

## The unique split vertex

Use the two preceding packets [sadowski-generic-mordell-weil](../sadowski-generic-mordell-weil/README.md) and [sadowski-recurring-inputs](../sadowski-recurring-inputs/README.md). In their coordinate \(v\), the two missing points of the affine conic are the roots of \(D=8+10v-v^2\). Put \(N=v^2-6v-8,\ F_0=v^4+76v^2+64,\ G=5v^2-2v-40\). The monic roots \(e_i\) are \(0,P,Q\), where \(P=6D(v-4)(v+2)F_0,\ Q=4DvG^2\). The original abscissa \(x\) gives \(X=DGF_0(1+x)\). The rational free generators \(G_1,G_2,G_3\) correspond to \(x=0,(21t+13-3u)/2,4t+1\). There are four rational torsion sections.

At the good rational parameter \(v=-7\), the specialized roots after integral translation and scaling are \(0,25189230,41751762\). The good reductions at 19 and 29 have respectively 16 and 32 points. The Frobenius discriminants are \(-60,-112\). The first is nonsquare at \(7,11,13,37,43,67,163\), the second at \(3,5,17,19\). A rational invariant line on the corresponding prime torsion would force a split characteristic polynomial. These exhaust the odd rational prime isogeny degrees by [Mazur, Theorem 1](https://www.math.columbia.edu/~goldfeld/Mazur-Goldfeld1978.pdf). A generic invariant line specializes at this good fiber, since prime torsion extends as a finite étale group over its characteristic-zero local ring and a generic subgroup extends there. The special curve's three 2-isogeny quotients all have just one rational nonzero 2-torsion point. The difference products at the roots are respectively nonsquare modulo 29 (residue 21), negative, and nonsquare modulo 19 (residue 12). This test follows by writing the 2-quotient of \(y^2=x(x^2+ax+b_0)\) as \(y^2=x(x^2-2ax+a^2-4b_0)\), whose remaining discriminant is \(16b_0\). Thus the generic three neighbors are also nonsplit. Each has only the dual edge leading back. Odd-prime representations are preserved by 2-isogenies, so the generic isogeny class has one fully split vertex. A rational isogeny with composite kernel factors through these prime edges after scalar multiplications: split its primary parts, remove maximal scalar torsion, and use the unique invariant line of each remaining cyclic prime-power subgroup.

## The two marked sections

A Weierstrass isomorphism preserving the group identity changes its abscissa affinely. Let \(O_0\) be the section corresponding to the new chart's input zero, and \(H\) a positive marked section. Write \(U=X(O_0)\), \(V=X(H)\). The three ratios
\[
r_i=(V-e_i)/(U-e_i)=1+a_i x
\]
are integral at infinitely many integral points of \(C\). Each is regular on \(C\) away from its two removed points. Indeed the graph including the original \(t,u\) has at least those two punctures and would have a third if the ratio had any further pole. Siegel's integral-point theorem then gives finiteness, with only a fixed finite set of denominator primes needed. The zero-input section is rational. For a rational destination abscissa the preceding recurring-input packet proves that a rational ordinate exists whenever the cubic product is a nonzero rational square infinitely often on the Pell sequence. In detail, a geometrically connected double cover with infinitely many lifts of integral \(t,u\) has genus zero and at most two punctures; integral generators of the finite normalization over the affine conic have uniformly bounded denominators at the lifts. Thus both missing points are ramified and they are the entire branch locus. Its class is \(kD\); the specialization \(2D=(4/b_0)^2\) along both positive Pell orbits forces \(k/2\) square. The preceding packet proves that the \(2D\) twist has only 2-torsion. A constant nonsquare twist gives no nonzero rational-square specializations. Neither section can be torsion or the point at infinity: the origin has three finite nonzero root factors, and a positive mark has strictly positive ratios. Distinct positive inputs have distinct abscissae.

## Uniform contact at the two infinities

At \(D=0\) adjoin \(\pi\) with \(D=\pi^2\) and use \(X'=X/D,\ Y'=Y/\pi^3\). This is the integral model with roots \(0,P/D,Q/D\). The first two nonzero roots are units whose difference has order 2 in \(\pi\), so this minimal model has geometrically multiplicative type \(I_4\). Equivalently its discriminant has order 4 and its \(c_4\) is a unit. Multiplication by 4 sends any point to the identity component. The involution on this ramified extension acts as negation on the transformed \(K\)-points, and fixes the residue field. On the smooth identity component every reduced point of the resulting subgroup after multiplication by 4 is therefore killed by 2. Hence every \([8]\)-multiple belongs to the formal group.

The code computes its logarithms with \(v=5+\sqrt{33-\pi^2}\). With \(a_2=-(P+Q)/D,\ a_4=PQ/D^2\) and signed \(w=1/\sqrt{X'}\), the normalized logarithm is
\[
\int_0^w (1+a_2z^2+a_4z^4)^{-1/2}\,dz.
\]
Signs chosen independently for the three generators leave linear independence unchanged. In the residue field at 101 with \(v=34\), the coefficients at \(\pi,\pi^3,\pi^5\) of the logarithms of \([8]G_1,[8]G_2,[8]G_3\), in order, are
\[
(13,72,52),\quad(1,59,82),\quad(44,65,95).
\]
Their determinant is 63 modulo 101. All displayed inversions have unit leading terms. In the code, three homogeneous duplications use \((n^2-a_4d^2)^2\) and \(4dn(n-(P/D)d)(n-(Q/D)d)\). A common factor \(\pi^c\) is removed after each iteration. The initial point has \(X'=GF_0(D+A)/D\), with \(A=0,(21N+13D-6(v^2+8))/2,4N+D\) respectively. At \(G_1\) the initial abscissa is \(X'=GF_0\); exactly \(X'-P/D=F_0D\) and \(X'-Q/D=GD^2\). The two factors \(F_0,G\) are units there, including modulo 101. Consequently the numerator and denominator in the first duplication have orders 4 and 6, giving an abscissa of order \(-2\). At \(G_2,G_3\) the initial abscissae already have order \(-2\), since their numerator terms \(A\) specialize to \(12(v-4),16v\), both units. Subsequent doublings at a formal point preserve this order in characteristic zero and at 101. These unit checks justify reducing the full logarithm calculation coefficientwise. Truncation at 80 retains the displayed coefficients after all common factors are removed.

Every nonzero free word now has \(\operatorname{ord}_\pi\log([8]H)\le5\), because an exact cancellation at all three orders would contradict the nonzero determinant in characteristic zero. Conjugation gives the same bound at the other infinity. For a point with \(X'\) of negative valuation, multiplication by 8 leaves its formal parameter's order unchanged in residue characteristic zero. It follows that \(\operatorname{ord}_D X(H)\ge-4\) everywhere in this group at the two infinities. The torsion-translation identity
\[
(X(H+T_i)-e_i)(X(H)-e_i)=(e_i-e_j)(e_i-e_k)
\]
then gives \(\operatorname{ord}_D(X(H)-e_i)\le7\). The three products on the right have respective local orders \(2,3,3\).

## Heights at arbitrary origins

For a place \(w\) of \(\overline{\mathbb Q}(v)\) put \(m_w=\min(0,w(P),w(Q))\); only \(m_\infty=-8\) is nonzero. Define \(H_U=\sum_w\max(0,m_w-w(U))\). At each place write \(w(U-e_i)-m_w=l_w+s_{i,w}\) with \(l_w=\min(0,w(U)-m_w)\) and \(s_{i,w}\ge0\). Then \(\sum_w s_{i,w}=8+H_U\), and \(\min(s_{i,w},s_{j,w})\le w(e_i-e_j)-m_w\), whose sum over the places is 8. Subtracting the three pairwise overlaps therefore gives
\[
 \sum_w\max_i w(U-e_i)\ \ge\ 2H_U-8 .
\]
At every place outside \(D=0\), integrality of \(r_i-1\) implies \(w(V-U)\ge\max_i w(U-e_i)\). At each of the two exceptional places the defect is at most \(7+4=11\). The degree of the principal divisor of \(V-U\) is zero, so \(H_U\le15\) and \(h(U)\le23\). Away from those same two places \(w(V)\ge\min(w(U),m_w)\); at either exception \(w(V)\ge-4\). Hence \(H_V\le23\) and \(h(V)\le31\).

## Finite enumeration and positivity

We use the previously certified canonical-height Gram intervals in characteristic 101. The six four-doubling degrees, in diagonal then pair order, are \(384,768,640,896,768,896\). Each corresponding height lies between \((3d-92)/1536\) and \((3d+30)/1536\), with least eigenvalue at least \(280/3072\). The height of a candidate is at most \(h(X)/2+5\). Thus each free coefficient has magnitude at most 15. For word \((a,b,c')\), apply the six Gram intervals with integer multipliers
\[
a(a-b-c'),\ b(b-a-c'),\ c'(c'-a-b),\ ab,\ ac',\ bc' .
\]
After identifying a word with its negative, this leaves 166 free origin words and 229 destination words. Allow all four torsion translates, 664 and 916 candidates respectively. Reduction at either prime 101 or 103, followed by the exact abscissa-degree test, leaves 219 and 398. A bounded characteristic-zero section reduces to finite abscissa of no greater degree; the independent positive-definite Gram estimate at 101 rules out a vertical pole for every word there. For the separate 103 replay, the computed reduced points and root differences are finite and nonzero for every candidate. Thus actual regular ratios have regular reductions: their only possible vertical denominator would make the generic residue identically infinite, whereas the direct ratio of the reduced nonroot sections is finite.

Over \(\mathbb F_{101}(v)\), write \(U=n_o/d_o\), \(V=n_h/d_h\) in lowest terms and \(\delta=n_hd_o-n_od_h\). Remove all factors of \(D\) from each denominator. For each \(i\), the remaining part of \(d_h(n_o-e_i d_o)\) must divide \(\delta\); infinity additionally requires \(\deg\delta\le\deg d_h+\deg(n_o-e_i d_o)\). A second implementation over \(\mathbb F_{103}(v)\) divides each original ratio numerator \((n_h-e_id_h)d_o\) by its pole denominator separately. A second formal-log calculation at 103 has determinant 25. The two rational-function computations retain exactly the following ordered pairs. A word lists three free coefficients followed by the torsion index \(0,1,2,3\) for the identity or the roots \(0,P,Q\).

| Origin | Destinations |
|---|---|
| \((1,0,0;0)\) | \((0,0,1;0),(0,1,0;0),(1,0,0;3),(1,0,2;3),(1,1,1;3)\) |
| \((1,0,0;1)\) | \((1,0,1;3)\) |
| \((1,0,0;3)\) | \((1,0,2;3)\) |

The first row gives precisely the five original marks by the preceding theorem. Write \(S=X(G_1)>Q>P>0\) at all positive Pell parameters, so \(P=S(1-1/b), Q=S(1-1/c)\). The middle origin has abscissa \(PQ/S\in(0,P)\); the three differences have both signs, preventing strictly positive \(r_i-1\). The last origin has abscissa \(S(c-1)/b=S(1+t)\). At this origin the known destination \(F\) has \(F-t=(1+ct)(16c-8)\), \(1+bt=R\) and \(1+ct=(t+1)R\). The three ratios minus one are therefore \(R(16c-8),(c-1)(16c-8),c(16c-8)\). Because the last two coefficients are consecutive this chart is primitive. Each origin fixes the coefficient ratios, so primitive positive coefficients leave no additional rescaling. This proves the table.

Run `node verify.mjs` from this directory. The formal calculation and the two rational-function enumerations use exact modular arithmetic.
