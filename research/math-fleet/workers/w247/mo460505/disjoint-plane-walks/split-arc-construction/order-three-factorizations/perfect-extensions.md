# Perfectness of the fourteen-point factorization forces a trivial marked stabilizer

Let A be a maximal 27-point 3-arc in a Steiner 2-(66,6,1) design. Suppose its triple system contains a marked subsystem S of order thirteen. Its other fourteen points H carry a one-factorization of the complete graph, with colors indexed by S. **If that factorization is perfect, the stabilizer of (A,S) is trivial.** The conclusion applies to every perfect one-factorization, and uses no symmetry condition on the twenty-six blocks disjoint from A.

The [general stabilizer calculation](../stabilizer.md) and [involution obstruction](../no-involutions.md) reduce the question to an element g of order three. On H it has two fixed vertices and four three-cycles. On S it has one fixed vertex and four three-cycles. The 39 exterior points form thirteen free orbits. In a perfect factorization the union of any pair of factors is a Hamiltonian cycle. The [physical enumeration](README.md) gives all seventeen subgroup-marked perfect types admitting this action. This count also agrees with Seah and Stinson's published perfect classification. [Seah and Stinson](https://doi.org/10.1090/S0025-5718-1988-0929557-1) · [Dinitz and Garnick](https://site.uvm.edu/jdinitz/files/2021/04/per14.pdf).

An exterior pencil covers the 27 arc points with two disjoint triples of S and a perfect matching on H using the other seven colors once each. Two distinct pencils may share at most one arc triple. Each of the 117 arc triples must occur on exactly three pencils. These conditions are necessary before any exterior six-block is considered.

For each literal factorization, choose all labelled STS(13) systems fixed by the prescribed permutation on the colors. The two abstract types contribute 1,296 and 648 such labelings before quotienting. The color permutations induced by automorphisms of the factorization normalizing the specified subgroup identify equivalent markings. For the seventeen models in the order in perfect.log, this leaves

```
1944 486 972 1944 486 486 972 486 1944 1944 972 972 972 486 486 486 1944
```

The model-and-section input spans 2,134,623 bytes with SHA-256 `136f4d9ef41f562778df42fe8d0dff1b1e755e58913bbad1805d14dce3b73991`. A second reconstruction from the seventeen four-orbit representatives, physically matching the fourteen vertices, regenerates this input byte for byte. It explicitly computes full factorization automorphisms before restricting to subgroup normalizers.

Choose a pair of disjoint subsystem triples and enumerate every rainbow perfect matching on the fourteen vertices with the complementary seven colors. This lists each possible exterior pencil once. Form its three translates and retain precisely the free pencil orbits whose three members have pairwise intersections of size at most one. Two candidate orbits are compatible when every pencil of one and every pencil of the other have intersection at most one. A candidate orbit can contribute one, two or three uses of a given arc triple.

The search must select thirteen compatible orbits meeting each of the 117 triple demands exactly three times. It branches on a still-required triple with the smallest excess of available incidence capacity. If an incident candidate is selected, subtract its multiplicities and remove incompatible candidates and candidates in excess of any demand. If total incidence capacity equals the residual demand, every remaining contributing candidate is forced. Otherwise the alternative branch omits the candidate. This visits every solution if one exists. [Search implementation](../circle/search.cpp) · [Literal pencil-orbit generator](pencil-orbits.cjs).

Across **17,982** distinct markings there were **5,542,946** candidate pencil orbits. The native search made **120,107,175** visits, the largest case used **116,154**, every case finished within its three-million-visit bound, and there were **zero** solutions. Its ordered per-case stdout has SHA-256 `c28d1120b4ccee3d74e7d66e4b1d2965c2e44980fd65d3f265398f484b925386`. The [receipt checker](check-perfect-replay.cjs) requires every case ID in order, zero cutoffs, both aggregate counts, the largest case, and this digest. Three genuine 39-pencil systems from the [cyclic packing construction](../README.md), partitioned into triples of pencils as positive controls, were each reconstructed successfully.

## Replay

The stream between the two processes below can be piped directly. The optional two integers following the output mode give an inclusive range of case IDs; each ID is 10,000 times its zero-based factorization index plus its zero-based relative marking. The `audit` output mode emits one candidate-orbit count per marking.

```sh
node rebuild-perfect.cjs frames | sha256sum
c++ -O2 -std=c++20 ../circle/search.cpp -o /tmp/perfect-mixed-cover
node rebuild-perfect.cjs orbits | /tmp/perfect-mixed-cover 3000000 > /tmp/perfect-mixed-results.log
node check-perfect-replay.cjs /tmp/perfect-mixed-results.log
python3 ../circle/calibration.py | /tmp/perfect-mixed-cover 3000000
```

The exhaustive result restricts the symmetry of these marked local direction designs. An asymmetric split arc and the unrestricted 133-point geometry remain possible.
