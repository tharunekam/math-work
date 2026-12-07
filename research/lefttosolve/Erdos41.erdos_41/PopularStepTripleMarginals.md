# Popular multiples of any step have bounded three-coordinate fibers

Let \(A\) be an ordinary integer \(B_3\) set of \(n\) distinct sites, of diameter at most \(Dn^3\), \(D\ge1\). All counts below distinguish the six ordered positions. For a signed defect \(d\), a record satisfies
\[
 a_1+a_2+a_3-a_4-a_5-a_6=d,\qquad a_i\in A.
\]
Call a record primitive here if its six sites are all different. Take positive integers \(H,s\) with \(H\ge48D\), \(Hs\le Dn^3\), and \(n\ge9216D\). There are at least \(H/(192D)\) different integers \(1\le k<H\) with all the following properties at the *same individual defect* \(d=ks\).

* There are at least \(n^3/(32D)\) records at \(d\).
* For each of the twenty choices \(I\) of three coordinate positions, prescribe an arbitrary set \(E_I\subseteq A^3\) of forbidden ordered projections. If \(\sum_I|E_I|\le n^3/(768D)\), at least \(n^3/(64D)\) primitive records avoid every forbidden projection. The tests can be chosen after inspecting the row and the defect.
* Of these survivors at least \(n/(13824D)\) can be chosen pairwise disjoint in all six sites. Under the uniform distribution on all survivors, every three-coordinate marginal has largest atom at most \(384D/n^3\). Its min-entropy is therefore at least \(3\log n-\log(384D)\); inspecting three sites leaves at most six ways to complete the whole record.

The result is uniform in \(s\), including steps for which \(Hs\) approaches the full physical span. Matchings are asserted separately at each popular defect.

## How the constants arise

Translate \(A\) to begin at zero. Each integer labels at most six ordered positive triples by ordinary \(B_3\); write \(R(d)\) for the number of records. Thus \(R(d)\le6n^3\) at every \(d\). Group the \(n^3\) positive triples by their sum modulo \(s\) and by the interval \([jHs,(j+1)Hs)\) containing the sum. At most \(3Dn^3/H+s\le4Dn^3/H\) groups occur. Cauchy–Schwarz gives at least \(Hn^3/(4D)\) ordered pairs in common groups. The zero defect removes at most \(6n^3\). The two signs occur equally often within groups, so the sum of \(R(ks)\) over \(1\le k<H\) is at least \(Hn^3/(16D)\). Terms below \(n^3/(32D)\) contribute at most \(Hn^3/(32D)\); the bound \(6n^3\) on each remaining term gives the stated number of popular multiples.

A noncanceling mixed label \(x+y-z\), meaning \(z\ne x,y\), has at most two ordered presentations in \(A\). Compare two such labels as positive triple sums. The negative site on one side must be the negative site of the other, then the positive pair agrees up to reversal. Ordinary \(B_3\) also gives ordinary \(B_2\) by padding. Thus any fixed nonzero directed two-site difference has at most one presentation.

At \(d\ne0\) the number of records with a repeated site is at most \(72n^2\). Equality of two sites on one side fixes one of six positional pairs and leaves at most \(n^2\) choices on that side, then at most six opposite triples. For a common site across the two sides there are nine choices of positions and at most \(n\) choices of site. After cancellation the four remaining sites satisfy \(a+b-c-e=d\). For each \(e\), the noncanceling label \(a+b-c=e+d\) has at most two presentations, for at most \(2n\) solutions. If \(c=a\) or \(c=b\), the residual nonzero directed gap has at most one presentation and the canceled site is free; this contributes at most \(2n\). Summing gives the other \(36n^2\).

Fix three coordinates of a primitive record. If the other three are on the same side, their sum is determined, allowing at most six orderings. If they have mixed signs, their noncanceling signed label is determined, allowing at most two. Consequently all projection exclusions cost at most \(6\sum_I|E_I|\) records. The numerical assumptions make this cost and the repeated-site cost each at most \(n^3/(128D)\). Subtract both from the popular lower bound. A specified site occurs in at most \(36n^2\) records at any fixed defect: choose its position and two further entries on its side, then complete the opposite triple. Greedily retaining one survivor eliminates at most \(216n^2\), which proves the disjoint bound.

## Every growing partition separates almost all near-collisions

Partition \(A\) into arbitrary cells of sizes \(m_j\) and put \(p=\sum_j(m_j/n)^2\). At a single nonzero \(d\), at most \(90n^3p+72n^2\) records reuse a cell in two of the six slots. Indeed there are fifteen slot pairs; enlarge each pair event to a three-coordinate event by adjoining any fixed third slot. Each such event has \(n\sum_j m_j^2\) possible triples and costs at most six times that number on primitive records. The nonprimitive cost covers all other records. Dividing by the lower bound at a popular defect shows the fraction of affected records is \(O_D(p+1/n)\). In particular any balanced partition into a growing number of cells separates all six sites in a proportion tending to one, at every popular defect simultaneously. The cells can encode ranks, physical bins, residues or joint deterministic classifications. The bound also holds for arbitrary prescribed forbidden pair relations after replacing \(\sum m_j^2\) by the size of each relation.

Over all \(0<|k|<H\), the same estimate holds for the fraction of records after aggregation, using the group lower bound above. Including zero costs another \(O_D(1/H)\). Thus for a fixed cubic budget and any growing \(H\), even arbitrarily slow growth, the three-coordinate control is already visible at the integer scale. This is independent of any continuum limit or smooth-frequency approximation.

## What passes to a tangent

Consider a sequence of such rows with \(n\to\infty\), bounded \(D\), and \(Hs=o(n^3)\). Pick any popular positive multiple, discard repeated sites, and put uniform mass on the surviving records. Scale the six one-based ranks by \(n\). A weak limit exists on the six-dimensional unit cube. Each of the twenty three-coordinate marginals is dominated by \(384D\) times Lebesgue measure on its rank cube: the finite density bound on grid atoms passes to boxes and then to Borel sets. If \(Q\) is a subsequential monotone limit of the physical rank quantiles at scale \(n^3\), the limit measure is supported on
\[
 Q(t_1)+Q(t_2)+Q(t_3)=Q(t_4)+Q(t_5)+Q(t_6).
\]
Coordinate marginals give zero mass to the discontinuities of \(Q\); convergence at moving continuity points follows from monotonicity, and the scaled defect tends to zero. The six ranks are distinct almost surely. Thus genuine nonzero short integer differences support a continuum coupling on exact equality, with simultaneous bounded densities in every three positions. A finite row still has only the permutation equalities at integer defect zero. These necessary conditions apply to every fixed cubic budget and do not exclude all such budgets.
