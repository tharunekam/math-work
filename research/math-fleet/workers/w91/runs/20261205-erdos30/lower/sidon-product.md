# Sidon products, fiber composition and integer lifts

A direct product of two near-optimal modular rulers does not interpolate their orders at near-optimal density. The loss persists for wrapped integer representatives and for polynomial graphs over a composite modulus. The statements below give exact counts for two layers and a positive criterion for using independently chosen fibers.

## Rectangle-free subsets of a Cartesian product

Let A⊂G and B⊂H be Sidon sets in additive abelian groups. Think of E⊂A×B as selected positions of a grid. E is Sidon in G×H if and only if its bipartite incidence graph has no 4-cycle. In one direction the four distinct corners of a rectangle have equal diagonal sums. Conversely, any additive collision in E gives the same unordered pair in each coordinate. Matching these coordinates in the same order is a trivial collision. Matching them in opposite orders gives the four corners of a rectangle, except when a row or column repeats, in which case the collision is again trivial.

More generally suppose the m source labels index one side of a grid, and there are t layers on the other side. Let dₐ count occupied layers at source a. If every two layers share at most C source labels and r=Σdₐ, counting pairs of incident layers at a fixed source gives

    Σₐ dₐ(dₐ−1) ≤ C t(t−1),
    r ≤ m + C binom(t,2),
    r(r−m) ≤ C m t(t−1).

The second bound uses d≤1+binom(d,2) for d≥0. The third uses Cauchy–Schwarz. In the additive product C=1. This covers arbitrary subsets and also injective separable additive encodings z(a,j)=u(a)+v(j) into another group, since any four distinct images of an occupied rectangle have equal diagonal sums. If a Sidon image has more than one representation, first select one representation per image.

The linear bound is sharp in the additive product whenever m≥binom(t,2), t≥1. Use one distinct source for each unordered pair of layers, joining it to both members of that pair. Give each remaining source one incident layer. This produces m+binom(t,2) edges without a 4-cycle. In particular two layers can give exactly m+1 marks. These incidence counts are the elementary 4-cycle-free bipartite graph bound, applied here to the additive product.

## Arbitrary fibers and the cost of concentrated projections

Let S⊂G×H, with G finite, with t>0 nonempty fibers over H, sizes nᵧ, and total size r. If S is Sidon, all nonzero ordered differences formed within any single fiber are globally distinct elements of G. Indeed, if a−b=c−d within G and both pairs are horizontal, the four original points give a+d=c+b in G×H. The swapped trivial matching would give a=b. Consequently

    Σᵧ nᵧ(nᵧ−1) ≤ |G|−1,
    r(r−t) ≤ t(|G|−1),
    t ≥ r²/(|G|−1+r).

Conversely, if the occupied labels in H form a Sidon set, globally distinct nonzero internal differences of the fibers are sufficient for S to be Sidon. A collision of two sums pairs the layer labels in one of the two possible orders. Rearranging those four points gives equal horizontal differences. A zero horizontal difference forces the matching to be trivial by cancellation. A nonzero horizontal difference forces the ordered horizontal pairs themselves to agree, which gives the other trivial matching. The fibers may use entirely different rulers.

For a product modulus |G||H|, m-sized nearly optimal first-factor sets have |G|∼m². If only t∼√|H| labels are occupied and both factor orders grow, this last bound prevents r∼√(|G||H|) when |G|≥|H|: r≤t+√(t|G|), hence r/√(|G||H|)≤t/√(|G||H|)+√(t/|H|) tends to zero. For a fixed t≥2, the sharper rectangle bound for an actual product of two Sidon sets gives r/(mt)≤1/t+o(1), and r/√(|G||H|)≤1/√|H|+o(1)≤1/√(t(t−1)+1)+o(1) as m grows. This prevents the desired subpower deficit in these models.

## Wrapped CRT and composite polynomial graphs

Suppose integer marks in an interval of N sites are distinct modulo M and have residues u(a)+v(j) mod M for their selected source-layer pairs. Compare two layers at sources that select both. Their signed integer differences all lie in the same residue class. Within a Sidon set a given nonzero signed integer difference occurs at most once. Among the integers between −(N−1) and N−1 each residue has at most 1+⌊2(N−1)/M⌋ representatives. This is a valid choice of C in the first display. In particular C≤2 if N≤M, or C=1 if 2(N−1)<M. The two-lift bound is sharp. For coprime moduli 3 and 4 use {0,1} in each factor. The four canonical CRT representatives {0,1,4,9} form an integer Sidon set, although their modular product contains a rectangle.

An arbitrary Sidon set of integers in [1,N] which occupies t>0 residues modulo h≥1 satisfies the stronger unrestricted projection bound

    Σᵧ binom(nᵧ,2) ≤ ⌊(N−1)/h⌋,
    r(r−t) ≤ 2t⌊(N−1)/h⌋.

Every increasing pair within one residue class contributes a different positive multiple of h. This argument allows arbitrary row-dependent translations and nonlinear choices inside the fibers. For an entire period N=g h, it gives r(r−t)≤2t(g−1).

There is a related obstruction to extending finite-field polynomial graphs to composite orders. Let n=u v, with gcd(u,v)=1, and let f:ℤ/n→ℤ/n respect the two CRT congruences, as every integer polynomial does. For a subset of residues x encode its graph by U·[x]ₙ+V·[f(x)]ₙ, where the brackets mean canonical representatives and U,V are fixed integers. Assume these encoded marks are distinct and Sidon. Regard the retained residues as an incidence grid with m=u source labels and t=v layers, exchanging factors if desired. For a fixed ordered pair of layers the difference of the two graph points is fixed modulo n in both coordinates, independently of the shared source. Each coordinate therefore has at most two signed integer lifts; the encoded differences have at most four possibilities. Thus each layer pair has at most four common sources, r≤u+4 binom(v,2) and r(r−u)≤4uv(v−1). In the balanced regime u∼v→∞ this gives O(u^{3/2}) marks against the target order uv. For fixed v≥2 it gives r≤u+O(v²). These conclusions allow arbitrary trimming and arbitrary fixed scalar weights, including choices that generate integer carries.

Even if f respects just the layer congruence modulo v, each layer has one fixed pair of residues modulo v. All signed internal vector differences have coordinates divisible by v and in [−(uv−1),uv−1], so at most (2u−1)²−1 nonzero vector differences are available across all layers. Repetition gives an equal nonzero encoded difference. Hence r(r−t)≤t((2u−1)²−1) for t occupied layer classes. This permits row-dependent changes in the other CRT coordinate.

The interval results concern specified constructions and concentrated projections. They leave general Sidon subsets of integer intervals and constructions using many more layer classes open. Ruzsa's survey describes the dependence of the known lower construction on nearby prime powers. Martin and O'Bryant give interleaved constructions with bounded representation multiplicity for generalized Sidon sets. [Ruzsa, 2026, §3](https://doi.org/10.1112/jlms.70702) · [Martin–O'Bryant, 2006](https://doi.org/10.1016/j.jcta.2005.04.011)

The companion [Lean source](SidonProduct.lean) contains the product equivalence, two-layer count, arbitrary-fiber criterion, finite injection bound, signed-lift dichotomy and counting of positive divisible differences. [Finite replay](verify_sidon_product.py) · [Replay output](sidon-product-replay.json)
