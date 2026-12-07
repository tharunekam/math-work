# An exponential bound for deterministic first-row prefix classes

Let $W_H(u)$ be the set of first-row sign words through degree $H$ beginning with a prescribed word $u$ that admit signed rows of weights two through nine making their product with the first row integer-flat through $H$. The constant in every row is $+1$. Then
$$
 \frac{|W_H(+,-,+)|}{2^{H-3}}\ll 2^{-17H/280}.
$$
Here the three signs are the coefficients at degrees one, two and three. Reflection gives the same statement for $(-,-,-)$. In particular this exponential rate holds on one quarter of the space of all first sign sequences. The ten-term calculation below sharpens the exponent on this three-sign cylinder from $17/280$ to $7/40$. It also gives a common rate of $1/280$ on half of all normalized first-row words, classified solely by the first four signs.

## A block of fresh signs

Write $A=1+\sum_{j\ge1}a_jx^j$ for the first row and $g_A(n)=[x^n]xA'/A$. For any full product $C$, $g_C(n)=g_A(n)$ whenever $\gcd(n,210)=1$, because the other eight weights do not divide $n$ at those indices. The support of a flat $C$ is fixed modulo two: its coefficient at each degree must be zero or must be a sign according to the coefficients of $\prod_{w=1}^9(1-x^w)^{-1}$ over the binary field. This sequence has 4,860 ones per period 10,080. Indeed $\prod_{w=1}^9(1+x^w)$ divides $(1+x^{315})^{32}=1+x^{10080}$ over that field: each odd part divides 315 and the sum of the powers of two in the nine weights is 21. The exact residue count is checked by two polynomial computations. Thus there are at most $2^{(27/56)H+O(1)}$ possible targets through $H$.

Fix one target and a sufficiently long initial raw prefix, and expose the remaining raw signs in increasing order. Let $n$ be an index coprime to 210 and $s$ its distance from the preceding such index. Always $s\le10$. Conditional on the raw coefficients through $n-s$, the next ghost has the form
$$
 g_A(n)=K+n\sum_{j=0}^{s-1} v_j a_{n-j},\qquad v_j=[x^j]1/A.
$$
For $n\ge2s-1$, changing the fresh block adds $D(x)$ of order at least $n-s+1$ to the past polynomial. Its squared order exceeds $n$, so the degree-$n$ change in $\log A$ equals the degree-$n$ coefficient of $D/A_{\rm past}$ exactly. Multiplying by $n$ gives the equation; all $v_j$ that it uses depend only on the fixed low coefficients. Finitely many earlier positions have no effect on the exponent.

For a uniformly random extension, the probability of the prescribed ghost conditional on all preceding signs is at most $M_s/2^s$, where $M_s$ is the largest multiplicity of a signed sum of $v_0,\ldots,v_{s-1}$. On the prefix $(+,-,+)$ the first four weights are $1,-1,2,-4$. The first two signs give maximum probability $1/2$; the first four give $1/8$. The latter follows by first taking the three weights $1,2,4$, whose eight sums are distinct, then adding the remaining independent weight. Adding further signs cannot increase a largest atom.

Every 210 consecutive steps across a full wheel have fifteen gaps of size two, fifteen of size four, fourteen of size six, two of size eight, and two of size ten. The chain rule now costs at least $15+3(33)=114$ bits per full wheel for each given target. The target choices use $210(27/56)=101.25$ bits per wheel. The difference gives $(114-101.25)/210=17/280$ bits per degree, proving the bound.

## A finite certificate for longer prescribed prefixes

For a normalized word of length nine, the reciprocal weights through $v_9$ are determined exactly. Put
$$
 M=M_2^{15}M_4^{15}M_6^{14}M_8^2M_{10}^2 .
$$
The fraction of raw extensions projecting to any fixed target through $H$ is $O((M/2^{210})^{H/210})$. Union over targets gives a positive exponential rate precisely when $M^4<2^{435}$ in this sufficient test. The file `receipt.txt` lists all 128 passing words, using bit $j$ for the event $a_{j+2}=-1$ and starting with $j=0$. These 128 words are exactly those for which the three low bits of the encoding form 1, 2, 5, or 7; hence the restriction depends only on $a_2,a_3,a_4$. Their largest $M$ is less than $2^{108}$, giving at least $(108.75-108)/210=1/280$ bits of saving per degree. For the three-sign prefix $(+,-,+)$ the maximum is less than $2^{72}$, giving the stronger rate $(108.75-72)/210=7/40$. The reflection of each cylinder has the same entropy bound. Other prefixes require additional information to obtain the same conclusion. Neither of these counting statements excludes an individual infinite extension.

Run `python3 -I replay.py`. The evaluator checks the largest multiplicities both by exact convolution and by direct enumeration of all signed sums, and checks the binary target support by both dynamic programming and polynomial long division.
