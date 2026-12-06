# Two simultaneous-square inputs and a rational Pell rotation

Let 0<A<B be coprime. Take distinct positive integer inputs X,Y whose four factors are squares:
$$
1+AX=P^2,\quad 1+BX=Q^2,\quad 1+AY=p^2,\quad 1+BY=q^2.
$$
For σ=±1 put Δ=B−A, K=B Pp−σA Qq, G=σPq−pQ, and W=σQq−Pp. Direct expansion gives K²−ABG²=Δ² and W²−Δ²XY=G². The only way for G to vanish would give X=Y. The rotation has norm-one parameters K/Δ and G/Δ. For either ε=±1 define

$$
C=\frac{\Delta^2(X+Y)+2\varepsilon\Delta W}{G^2}.
$$

Then 1+CX=(W+εΔX)²/G², with the same identity at Y. Thus whenever C is a positive integer distinct from A,B, both cubics at X,Y are integer squares. More generally write C=P₀/S in lowest terms. The primitive coefficient triple is (SA,SB,P₀). It retains both marked positive integers precisely when S divides gcd(X,Y), and its inputs are X/S,Y/S. All sign choices above are tested in the accompanying verifier.

## Relation with integral raw constructions

In the adjacent-input construction write the normalized rational parameters n=K/Δ and g=G/Δ; the sign of g can be absorbed in the chosen roots. Suppose the final primitive coefficients are A,B,C and both consecutive normalized inputs are integers with individual-square factors. If either fixed height (n−1)/(2A) or (n−1)/(2B) is integral, then n is an integer. Let h=gcd(A,B). For the coprime first pair A/h,B/h and scaled inputs hX,hY the determinant of the two root pairs shows that the denominator of hg divides (B−A)/h. The norm equation shows its square divides (A/h)(B/h). These two integers are coprime, so hg is integral. Write g=m/q in lowest terms; hence q divides both A and B. Put w= nX+gPQ with the chosen signed roots. The addition identity X+Y=g²(A+B)+2nw gives gC=g(A+B)+2(n±1)w/g. This expression has denominator dividing |m|, since w/g=nX/g+PQ. Its denominator also divides q because C is integral. Thus q divides C, and primitivity implies q=1. The searches below focus on nonintegral n, complementary to these fixed-mark constructions.

For an explicit subfamily, take an integer norm-one point H²−ABt²=1. Then X=(A+B)t²−2Ht and Y=(A+B)t²+2Ht have individual-square factors. The crossed choice of signs gives (n,|g|)=((A+B)/(B−A),2/(B−A)). Its two candidate third coefficients are
$$
C_+=B(B-A)^2t^2-(B-A),\qquad C_-=A(B-A)^2t^2+(B-A).
$$
The corresponding regular input is ((B−A)²t²−2)/A or ((B−A)²t²−2)/B when integral and positive. For A=1 the positive branch always has that regular input. The older quartic with B=t²+2 is one specialization; the verifier also recovers examples arising from different relative rotations.

## Search and four-input follow-up

For each coefficient pair the program obtains every individually-square input in the specified box by complete binary product projection and checks the four root equations directly. For each pair of inputs it tries both signs, testing only n outside the integers. We used these first-pair and input ranges.

| A range | B range with B>A | Bound on X,Y | Third coefficient scaling |
|---|---|---|---|
| 1 | 2 to 180 | 10²⁴ | S=1 |
| 2 to 10 | 3 to 100 | 10²⁴ | S=1 |
| 1 | 181 to 1,000 | 10²⁸ | S=1 |
| 1 to 4 | 2 to 100 | 10²² | S>1 with S dividing both inputs |

On every resulting chart we tested all projected simultaneous-square inputs from its source pair, the regular candidate, and all integer x from 1 through 32,768. The 33,913 indexed charts account for 1,111,261,184 positions. There were 46 indexed four-mark results representing 44 different triples. No chart in this scan produced five. Familiar examples include the quartic family and (1,6,2015). We reconciled the actual 381 distinct entries in two-saturation/two-orig-certificates.jsonl.gz and the 457 rows in pell-secant-orbits/source-models.json, then removed the already treated quartic formula. The following six models remained outside those particular sources. This classification of overlap is local to those catalogs.

| Coefficients | Positive inputs |
|---|---|
| 1,91,134135 | 1,360,1473,3024120 |
| 1,110,5227531 | 4,360,528,47522 |
| 1,161,1680 | 1,3,17,120 |
| 2,65,10857 | 7,40,83,264 |
| 1,21,703 | 1,8,23464,103040 |
| 1,826,2588685 | 5,1368,3133,13224 |

For these six models, complete square-class projection through 10¹⁵⁰⁰ recovered exactly the four displayed inputs in each case. There were 16,871 projected abscissas before the final cubic tests. The pair projector, local class filtering and exact backsubstitution are those described in SplitPencilCensus.md.

We also replaced each one of their three coefficients, retaining each of the six possible input pairs. For a replacement c at u,v, the known replaced coefficient c₀ determines the necessary squarefree class of (1+cu)(1+cv), namely that of (1+c₀u)(1+c₀v). We enumerated that class through c≤10²⁵⁰, tested both complete cubic values to remove the spurious orientation, and checked how many of the four source inputs survived. There were 8,550 pair-projection events and 7,058 different valid replacements counted per source and coefficient slot. Only one different model kept three of the source inputs: (1,8,161), retaining 1,3,120 with additional regular input 19. No replacement kept all four original inputs.

Run `node rational-rotations.mjs` and compare the output to rational-rotations.json. The four-mark triples are proved by direct integer checks. The upper bounds in the projection and deformation searches are finite.

