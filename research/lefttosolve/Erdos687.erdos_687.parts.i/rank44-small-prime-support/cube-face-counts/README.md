# All affine cubes among the extremal rank-44 gap starts

In one period of the squarefree radical, the 48 width-616 starts have exactly **1,128 edges, 384 affine squares and 18 affine three-cubes**. The earlier direct rank-44 checker already enumerated these unordered vertex sets for the four primes 307, 311, 313 and 317. The general formula below proves the counts for every choice of four distinct free primes at least 307 and extends them to every alphabet size and cube dimension.

## Permutations in two layers

Let H be a Sidon set of k integers, including uniqueness of sums with repetitions. For each of k cyclic coordinates select an odd prime greater than twice the diameter of H. Let P consist of the k! permutations of H in those coordinates. Put P and a translate of −P in two distinct layers of an additional cyclic coordinate. Assume the difference between these layers has order greater than two. Denote the union by S. An affine d-cube is the set of the subset sums of d increments added to a vertex, with all 2ᵈ vertices distinct.

Let $D_m$ count the derangements of m symbols and write

$$A(x)=\sum_{m\ge2}D_m x^m/m!=e^{-x}/(1-x)-1.$$

The number of d-cubes in P and the number of extensions of such cubes across the two layers, respectively, are

$$I_{k,d}=\frac{(k!)^2}{2^d d!}[x^k]e^xA(x)^d,\qquad
J_{k,d}=\frac{(k!)^2}{2^d d!}[x^k]\frac{A(x)^d}{1-x}.$$

The full number of d-cubes is $C_{k,d}=2I_{k,d}+J_{k,d-1}$, taking $J_{k,-1}=0$. For rank 44 the alphabet is {134,153,168,194}, the four half-indices surviving the 40-prime core. The least free prime exceeds twice the alphabet diameter. The two orientations of the core give the required extra layers. Translations and invertible affine changes in the individual coordinates preserve all the counts.

## Proof

Project an internal square to a single coordinate. Its opposite pairs have equal sums. The modulus bound lifts the equality to the integers. The Sidon property then identifies the unordered pairs, so at least one of the two increments vanishes in that coordinate. It follows that internal directions have pairwise disjoint supports. An increment permutes the symbols on its support without fixed points. Conversely, disjoint blocks of at least two coordinates with a derangement of the starting symbols on each block always give an internal cube.

For ordered block sizes $m_1,\ldots,m_d\ge2$ and $r=k-\sum m_i$ inert coordinates, there are $k!/(r!\prod m_i!)$ choices of the ordered blocks. Each initial permutation allows $\prod D_{m_i}$ choices of their derangements. The inclusion-minimal nonempty coordinate supports of differences between vertices of a cube recover its blocks. For any one base corner, the vertex differing from it on exactly a given block is unique. Hence there are precisely $2^d d!$ descriptions per vertex set. Dividing by this number and summing over the sizes proves the formula for I.

At most one direction can cross the layers. From a fixed corner, every such direction would have to project to the same nonzero difference in the layer coordinate. Twice that difference gives neither allowable position relative to the corner. For any internal cube in P, take its face translated into the reflected layer. If an active coordinate takes distinct values a and b, the underlying reflected symbols c and d must satisfy $a+c=b+d$. Sidon uniqueness forces $c=b$ and $d=a$. Thus all active coordinates of the reflected permutations use the corresponding values of the diagonally opposite vertices. Each of the r! permutations of the r unused symbols can be placed on the inert coordinates. The sums are then constant coordinate by coordinate, proving that the two constructed faces are translates. Different choices give different faces. No other choices remain. Weighting the previous enumeration by r! replaces $e^x$ with $(1-x)^{-1}$, proving the formula for J. Every crossing cube has exactly one face in P.

## Consequences

The bivariate generating series for the full counts is

$$\sum_{k,d\ge0}\frac{C_{k,d}}{(k!)^2}x^k y^d
=\left(2e^x+\frac{y}{1-x}\right)\exp\left(\frac y2\left(\frac{e^{-x}}{1-x}-1\right)\right).$$

For $k=2t+1\ge3$, a maximum cube has dimension $t+1$. Its internal face either uses t pairs and leaves one coordinate inert, or uses one triple and $t-1$ pairs. The total number is

$$\frac{(k!)^2}{4^t t!}\left(1+\frac{2t}{3}\right).$$

For even $k=2t$ only the perfect pairing case occurs, giving $(k!)^2/(4^t t!)$.

For fixed $d\ge1$ and $k\to\infty$,

$$C_{k,d}\sim\frac{e^{1-d}(1+1/d)}{2^{d-1}((d-1)!)^2}\,k^{d-1}(k!)^2.$$

The proportion crossing the layers tends to $d/(d+1)$. Both contributions to the coefficient have a pole of order d at x=1. Their leading Laurent coefficients are $2e^{1-d}/(2^d d!)$ and $e^{1-d}/(2^{d-1}(d-1)!)$, respectively. Removing the finite principal parts leaves entire functions.

The verifier directly enumerates cube vertex sets by repeatedly adjoining disjoint translated copies in actual products of residue groups. It separately evaluates the derangement formula, including dimension zero and checking that the next dimension is empty. The archive includes complete counts for k=2,3,4,5.

[Earlier energy and maximum-dimension result](../sidon-permutation-fibres.md) · [The arithmetic identification of the 48 starts](../extremal-starts.md)
