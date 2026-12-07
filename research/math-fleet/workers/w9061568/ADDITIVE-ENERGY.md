# Additive energy and long progressions in the difference set

Let S be a finite set of n≥1 points of a real affine space, no five on a line. Use vector coordinates for the additive energy E(S), the number of ordered quadruples with a+b=c+d. There are absolute c,C>0 such that

    E(S) ≤ C n³ exp(−c (log(2+n))^(1/5)).

Consequently, uniformly for λ≠0,1, the number Tλ of pairs (a,b)∈S² for which (1−λ)a+λb∈S satisfies

    Tλ ≤ C n² exp(−c (log(2+n))^(1/5)).

In particular, in a hypothetical sequence with positive density of four-point lines, covering a positive-density line subfamily by prescribed affine ratios of triples requires at least exp(Ω((log n)^(1/5))) ratios. Here a line is covered when three distinct points on it realize one of the ratios, in some order. The constants in the two displayed estimates may differ. These bounds improve the logarithmic version in AFFINE-RATIOS.md. They apply equally to the shape multiplicities in grid/product-bound.md.

## Difference-set obstruction

Write b=|B| for a nonempty five-free subset with |B+B|=Db. If I is any one-dimensional (nonconstant) arithmetic progression inside 2B−2B with distinct terms, its length L satisfies L≤4D⁵. Indeed, in each fiber of the addition map B×I→B+I the first entries lie on one translate of the line containing I. There are at most four possible first entries and each determines the second entry. Thus bL≤4|B+I|. On the other hand B+I⊆3B−2B and the sum-difference form of Plünnecke–Ruzsa gives |3B−2B|≤D⁵b. Length-one sides obey the same bound.

Apply Sanders's Theorem 11.3 to A=S'=B in the torsion-free ambient additive group. For clarity, S' here denotes the second input of the theorem. It gives a proper symmetric coset progression M inside 2B−2B, of rank r=O((log(2D))⁴) and cardinality at least b exp(−O((log(2D))⁴ log(2log(2D)))). The finite subgroup in this progression is trivial. Its coordinate segments are one-dimensional arithmetic progressions in M. Properness ensures the nontrivial segments have distinct terms. Each side length is at most 4D⁵, hence |M|≤(4D⁵)^r. Comparing the two inequalities gives

    log(2+b) ≤ C₁ (log(2D))⁵.

The geometric hypothesis enters only through the multiplicity bound for B+I.

## From energy to repeated ratios

Set K=n³/E(S)≥1. Reiher–Schoen's Theorem 1.2 with parameter 1/4 yields B⊆S with b≥3n/(4√K) and |B−B|≤C₂ K⁴b. Write D'=|B−B|/b. By Plünnecke with base B and increment −B, there exists nonempty X⊆B with |X−B−B|≤(D')²|X|. This yields |B+B|≤(D')²b; in particular D≤C₃K⁸. Substitution shows log(2+n)≤C₄(log(2K))⁵. Rearranging and using E(S)=n³/K proves the energy bound.

Cauchy–Schwarz gives Tλ²≤nE(S) using the mixed energy calculation in AFFINE-RATIOS.md. For a finite ratio list, assign a witnessing ordered pair to each four-point line, together with its ratio. The distinct endpoints identify the line. Summing the bound for Tλ proves the incidence consequence. There is no argument here forcing such a list of sufficiently small size for an arbitrary real configuration.

## Sources

- Tom Sanders, *On the Bogolyubov–Ruzsa lemma*, Analysis & PDE 5 (2012), Theorem 11.3, including the torsion-free exponents. https://doi.org/10.2140/apde.2012.5.627
- Christian Reiher and Tomasz Schoen, *Note on the Theorem of Balog, Szemerédi, and Gowers*, Theorem 1.2. https://doi.org/10.1007/s00493-024-00092-5
- Yufei Zhao, *Graph Theory and Additive Combinatorics*, section 7.3, Plünnecke–Ruzsa inequality. https://ocw.mit.edu/courses/18-225-graph-theory-and-additive-combinatorics-fall-2023/

## A lower construction for one fixed ratio

Solymosi and Stojaković's construction for even k, specialized to k=4, produces n-point planar configurations without five collinear and at least n² exp(−C√log n) lines carrying four equally spaced points. In their construction a fixed-length chord with endpoints p and q on one sphere is extended by the points 2p−q and 2q−p on another sphere; a linear projection preserves these four positions and all incidences. Every such line supplies the same midpoint ratio λ=1/2. Thus even restricting the ratio list to a singleton does not allow a uniform O(n^(2−η)) bound for any fixed η>0. The known lower construction still has density tending to zero.

- József Solymosi and Miloš Stojaković, *Many collinear k-tuples with no k+1 collinear points*, Section 2.1, equations (5)–(7). https://people.dmi.uns.ac.rs/~milosst/collinear.pdf
