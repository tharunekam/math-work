# Independent Bose generators for ordinary Sidon rulers

Three independently generated quadratic Bose charts cover a known 11-mark ruler of diameter 72 and a known 13-mark ruler of diameter 106. For each of these particular rulers, three charts from any **single** generator, with arbitrary independent translations, reflections and choices of representatives, leave at least one mark uncovered. The verifier tests all possible generator orbits and translations. These are finite constructions for the lower side of Erdős 30. A bound for all large endpoint lengths remains open.

## Finite constructions

Let $F=\mathbb F_q$, $E=F(\theta)$ with $\theta^2=\delta$ nonsquare, and $V=q^2-1$. For a primitive $g\in E^\times$, put $D=\{\log_g(\theta+a):a\in F\}$ modulo $V$. Each row uses the first primitive $g=a+b\theta$ under the order specified in the verifier. A chart $(u,t)$ is the logarithm set $uD+t$ modulo $V$ for a unit $u$. The points listed for a chart are the ordinary integer representatives used in the ruler.

| Order | Chart placements and retained marks | Diameter | Best diameter of one full chart |
|---|---|---:|---:|
| 7 | $(5,14)$ retains $18,23,25$. $(17,31)$ retains $0,1,4,10$. | 25 | 28 |
| 11 | $(1,99)$ retains $1,28,33,72$. $(31,95)$ retains $0,54,64,70$. $(41,44)$ retains $4,13,47$. | 72 | 74 |
| 13 | $(1,32)$ retains $2,59,70,99,106$. $(11,124)$ retains $37,85,89,98$. $(89,18)$ retains $0,5,25,43$. | 106 | 111 |

The rulers themselves are published examples. The new finite findings are the mixed-chart realizations and the common-generator obstructions. The seven-mark example also admits a two-chart common-generator realization. Its diameter is minimal even among unrestricted rulers, as an exhaustive check of all $\binom{24}{6}=134596$ normalized seven-mark subsets of $[0,24]$ confirms. Translating the three displayed rulers by one puts them in the positive intervals of lengths 26, 73 and 107 used by $h$. [Published ruler table, slide 25](https://simons.berkeley.edu/sites/default/files/2024-03/ECC24-2%20Frank%20Kschischang%20Slides%20%281%29.pdf#page=25)

For a fixed generator, all affine $F$-lines avoiding zero are scalar multiples of one line. Indeed, the stabilizer of $\theta+F$ fixes its direction $F$, hence lies in $F^\times$, and then the translation in the quotient $E/F$ forces the stabilizer to be trivial. The number of lines avoiding zero is $(q+1)(q-1)=V$. Thus fixing the generator and allowing all lines, offsets and independent reflections is exactly one signed translation orbit of residue sets. The verifier computes all such orbits for every unit $u$. There are respectively 4, 8 and 12 orbits at orders 7, 11 and 13. For each translated chart it forms the subset of ruler positions covered. Within each orbit it takes all unions of two or three such subsets, including repeated choices. The greatest cardinalities are respectively 7, 10 and 12. The displayed charts in each row occupy distinct orbits. This coverage argument permits any number of integer periods in the choice of representatives.

The shortest integer interval containing all $q$ residues of a full chart has diameter $V-G$, where $G$ is its largest circular gap. Cutting at that gap attains this diameter. Any interval of strictly smaller diameter misses a residue, by the same circular ordering. This proves the single-chart comparison by finite enumeration. Sidonicity of each displayed union is checked directly by its $\binom q2$ distinct positive distances.

## Cross-correlations of an independent generator for every odd order

Set $u=1+V/2$ for an odd prime power $q$. Since $8\mid V$, $u$ is a unit modulo $V$. For $s\in E^\times$, write
\[
C(s)=|(\theta+F)\cap s(\theta+F)^u|.
\]
Choose $\theta$ of trace zero with $\theta^2=\delta$ nonsquare. Then $C(1)=(q-1)/2$ and $C(-1)=(q+1)/2$. On the remaining $V-2$ scalar translations, the complete distribution is
\[
\begin{array}{c|ccc}
C(s)&0&1&2\\ \hline
\#s&(q^2+4q-13)/4&(q-1)^2/2&(q^2-1)/4 .
\end{array}
\]
For arbitrary affine lines in the two charts the same multiset holds, since scalar changes permute the translations.

To prove this, let $\chi$ be the quadratic character of $F$ and let $N$ denote the norm $E\to F$. Then $z^u=z\chi(Nz)$. The line $L=\theta+F$ and $-L$ are disjoint. The number of marks of each sign is determined by
\[
\sum_{a\in F}\chi(N(\theta+a))=\sum_{a\in F}\chi(a^2-\delta)=-1.
\]
Indeed the number of pairs $a,y$ with $y^2=a^2-\delta$ equals both $q+\sum_a\chi(a^2-\delta)$ and $q-1$, by the factorization $(a-y)(a+y)=\delta$. This gives the two exceptional intersections. For $s\notin\{1,-1\}$ neither $sL$ nor $-sL$ equals $L$. Each intersects $L$ in at most one affine point, giving $C(s)\le2$.

Every nonidentity ordered ratio of two marks of $L$ occurs exactly once outside $F^\times$. A ratio in $F^\times$ would imply equal marks, since the $\theta$ coefficient on both sides forces that scalar to be one. If two ratios outside $F^\times$ agree, the intersection of $L$ with its scalar multiple contains both numerators and hence the numerators coincide. There are $q(q-1)$ pairs and $|E^\times\setminus F^\times|=q(q-1)$ possible ratios. Raising to $u$ permutes this complement, so the identical assertion holds for $L^u$. Counting shared marks and then ordered pairs of distinct shared marks gives
\[
\sum_s C(s)=q^2,\qquad \sum_s C(s)(C(s)-1)=q(q-1).
\]
Subtracting the contributions at $1,-1$ yields the table.

For $q\ge5$ this generator gives neither a translate nor a reflected translate of $D$. A translate would produce overlap $q$. Any reflected translate has overlap at most 2 against every translate of $D$, since a point in that intersection belongs to an unordered pair with a fixed sum in the cyclic Sidon set $D$. The exceptional overlap $(q+1)/2$ exceeds 2.

## Which individual half-period switches preserve all cyclic differences?

The half-period twist multiplies each field mark by a sign. Allow a completely independent sign $(-1)^{f(a)}$ for each field coordinate $a\in F$, with $f:F\to\mathbb F_2$. For each $a\ne b$ define
\[
c=(a^2+ab-2\delta)/(b-a),\qquad d=-a-b-c.
\]
The signed marks form a cyclic Sidon set **if and only if**
\[
f(a)+f(b)+f(c)+f(d)=0\quad\text{in }\mathbb F_2\qquad(a\ne b).
\]
Indeed the marks remain distinct after projection modulo the subgroup $\{1,-1\}$ since the original nontrivial ratios avoid $F^\times$. Each ordered pair for the ratio $r=(\theta+a)/(\theta+b)$ is paired with the unique ordered pair for $-r$. Expanding $(\theta+c)(\theta+b)=-(\theta+a)(\theta+d)$ gives exactly the displayed $c,d$. Switching individual signs preserves uniqueness of ratios exactly when those two ratios are switched together. Distinct pairs of ratio classes modulo $\{1,-1\}$ cannot collide. Reversing an ordered pair gives the same four-term equation, allowing the finite verifier to use $a<b$ in prime fields. Uniqueness of nonidentity ordered ratios is equivalent to cyclic additive Sidonicity of the exponents, including equal-summand cases.

Constant switches and the switch $(-1)^{f(a)}=\chi(a^2-\delta)$ are linearly independent for every odd order. The second switch is precisely the unit multiplier just analyzed. Binary elimination gives nullity exactly two for every odd prime $3\le q\le257$. Hence, over this tested range, all full-chart independent half-period switches preserving cyclic Sidonicity are the original chart, its half-period translate, the independent multiplier chart and its half-period translate. The finite rank assertion is separate from the uniform correlation and exact-equivalence theorems. The ordinary mixed placements above permit independent translations of the charts and retain only subsets, so the cyclic full-chart conclusion does not restrict them to those four possibilities.

Run the standard-library command below from this directory to reproduce the complete finite record.

~~~sh
python verify.py | diff - evidence.json
~~~
