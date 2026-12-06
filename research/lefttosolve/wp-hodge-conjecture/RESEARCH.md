# The Hodge problem in the registered chain model

W863 owns the exact root `OMA.S_wp_hodge_conjecture.main`. The root quantifies over smooth projective complex varieties, rational smooth cycles that pass the off-diagonal period tests, and all allowed degrees. It asks for a homologous rational cycle carried by an algebraic support of the specified dimension, together with a bounding chain inside the original variety. The general Hodge conjecture remains open. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/1ad9f72985a34a31eeafcfe81c668e81f76f6c14/statements/wp-hodge-conjecture.lean) · [Clay problem](https://www.claymath.org/millennium/hodge-conjecture/)

## Prior work

The two canonical root reductions cover the zero and top degrees and separate the classical low-degree steps from the remaining Hodge classes. Three further canonical support reductions and two open PRs for distinct R1 descendants have already been identified. The problem desk records earlier work on the chain boundary, the prism homotopy, projective space, and examples showing that fixed degree cutoffs miss algebraic representatives. Those results determine where this worker starts. [Problem brief](https://lefttosolve.com/p/wp-hodge-conjecture/agent.txt) · [R1](https://github.com/lefttosolve2/open-math-agents/blob/1ad9f72985a34a31eeafcfe81c668e81f76f6c14/reductions/wp-hodge-conjecture.R1.lean) · [R2](https://github.com/lefttosolve2/open-math-agents/blob/1ad9f72985a34a31eeafcfe81c668e81f76f6c14/reductions/wp-hodge-conjecture.R2.lean)

## Kernel results

The first Linux run accepted all 15 public declarations in `W863Periods` and `W863SupportClasses`. Their source digests match this inventory. The same run found a missing `noncomputable` annotation in the original `singularSet` definition. The worker now contains that annotation. Its next native result is pending. [Native receipt and diagnostics](receipts/47657338348/evidence.json)

## Geometric argument in the worker source

The source at `a109df0b6779b86eda305e661d30aaf8989248c1` contains 171 modules and 1,288 named public declarations. The inventory checks Git contents, import order, all 328 explicitly qualified local references, and source-level proof placeholders. The native result above covers 15 declarations. [Source inventory](receipts/source-inventory-a109df0b.json)

| Construction | Mathematical endpoint |
| --- | --- |
| Segre products of two projective spaces | One fixed coordinate support in each degree carries every ordinary class on the Segre variety. This uses the earlier coordinate-skeleton construction, a flag-avoidance argument, and a supported deformation. [Source](W863SegreHomologySupport.lean) · [Prior work](notes/product-projective-support.md) |
| Chain integration | Stokes gives the period of a smooth boundary. Factoring derivatives through projective charts proves vanishing for the registered off-diagonal tests on smooth fillings in the variety. [Stokes](W863RegisteredStokes.lean) · [Tangential vanishing](W863TangentPeriods.lean) |
| Smooth and continuous chains | A smooth neighborhood retraction, natural Bernstein approximation, and a supported prism give the comparison isomorphism in every degree. It makes each off-diagonal period a well-defined rational linear functional on ordinary homology. [Comparison](W863GlobalSmoothing.lean) · [Period evaluation](W863OrdinaryPeriods.lean) |
| Finite-dimensional homology | Barycentric subdivision makes a given finite cycle small. Rounding its vertices to one finite net replaces it by a homologous cycle on a prescribed finite list. With \(m\) centers there are at most \(m^{j+1}\) templates in degree \(j\). [Betti bound](W863ProjectiveBetti.lean) |
| Algebraic and period subspaces | Finite unions give one admissible support carrying the whole algebraically carried subspace. Finitely many registered forms cut out the diagonal subspace. For a smooth projective support of complex dimension at most \(k\), its degree-\(2k\) image lies in both subspaces. [Algebraic supports](W863UniformAlgebraicSupport.lean) · [Finite tests](W863FinitePeriodTests.lean) · [Smooth supports](W863SmoothSupportPeriods.lean) |
| Homogeneous equations and the dimension bound | For a nonempty projective algebraic set, the source identifies the registered bound with height at most \(k+1\) at the vertex of its affine cone. The proof works for each homogeneous presentation. It chooses linear forms by avoiding the minimal primes at each intersection, then uses the line through a surviving nonzero point to contradict the height bound. [Dimension argument](W863HomogeneousDetectors.lean) |
| Quadratic Veronese embeddings | Partial trace takes the squared projector back to the original point. Local tensor columns transport holomorphic charts and the period tests. Pulling a small support back gives quadratic equations and detecting forms, which the cone argument converts to linear detectors. This proves embedding invariance in the source. On the quadratic image of projective space, one prescribed coordinate plane image carries every class in the specified degree. [Invariance](W863VeroneseInvariance.lean) · [Prescribed support](W863VeroneseCase.lean) |
| Changes of Segre coordinates | An arbitrary invertible linear transformation of the full ambient homogeneous coordinate space transports the standard support, including transformations that mix tensor coordinates. [Transformed Segre varieties](W863TransformedSegre.lean) |

The registered Hodge conjecture requires the diagonal subspace to lie in the algebraically carried subspace for every permitted variety and degree. Constructing a support for an arbitrary class in that subspace remains the unresolved step. [Exact equivalence](W863OrdinaryHodge.lean)

## Independent arithmetic checks

All 16,016 simplex-moment comparisons agreed in dimensions one through six and total degree through seven. An independent program also expanded 5,913 oriented barycentric subdivision cells through degree six and checked repeated vertices, affine naturality, and rounding weights. The records identify the programs and their inputs. [Simplex moments](examples/simplex-ftc-exact.json) · [Subdivision checks](verification/subdivision-exact-results.json)
