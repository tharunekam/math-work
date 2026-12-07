# Prime-order automorphisms of the fourteen-point factorization

Kaski and Östergård classified all one-factorizations of the complete graph on fourteen vertices. Their Table 3 gives **2,742** isomorphism classes with full automorphism group of order five, **168** with order ten, and no other group orders divisible by five. A split maximal 27-arc with a marked Steiner 13-section in a direction design has stabilizer of order one or three. Consequently, **if the fourteen-point factorization inside this arc has any order-five automorphism, the marked arc has trivial stabilizer**. Every nonidentity marked stabilizer would act on the fourteen points with two fixed vertices and four three-cycles. [Published classification](https://arxiv.org/pdf/0801.0202) · [Action on the exterior pencils](../stabilizer.md) · [Exclusion of involutions](../no-involutions.md).

The independent reconstruction here uses 45,216 normalized factorizations. It recovers the two published counts exactly from the literal edge tables. It also supplies the four thirteen-symmetric factorization types that can carry an order-three action, for geometric extension testing.

## A direct reconstruction at order five

An automorphism of order five on fourteen vertices has either four or nine fixed vertices. It fixes at least three of the thirteen matchings. Every invariant matching pairs the fixed vertices among themselves, so there are four fixed vertices and two five-cycles. Every pair of fixed vertices determines a fixed matching. The six pairs are therefore partitioned into the three distinct matchings on four vertices. Each of these matchings restricts on the ten moving points to a constant-difference parallel matching between their two five-cycles. Edges internal to a moving five-cycle cannot belong to an invariant matching, because their translates meet.

Use coordinates modulo five on both moving cycles. Changing relative origins and the common generator acts as the full affine group on the five differences. All three-subsets of differences are equivalent, since their complements are pairs and this affine group is doubly transitive. Relabeling the four fixed vertices permutes their three matchings arbitrarily. These choices put the three fixed matchings in the form encoded in the program.

There remain fourteen free edge orbits and ten moving factors. Each moving factor must meet seven different edge orbits. Its five translates cover them all. The [enumeration](five.cjs) finds 2,736 candidate matching orbits on 84 support masks, and 45,216 pairs of such orbits with complementary masks. The normalizer fixing the three prescribed matchings has sixteen effective cosets modulo the chosen five-cycle. Explicit relabeling leaves 2,910 subgroup-marked candidates. For each, the program reconstructs all vertex automorphisms, allowing all permutations of the factors. The multiset of lengths of the two-factor cycles through each vertex restricts the vertex images. The exhaustive remaining search propagates forced matching partners and branches over every unused compatible image.

The resulting orders are exactly five for 2,742 cases and ten for 168. Either order gives just one subgroup of order five. Thus the subgroup-marked enumeration is also the unmarked enumeration. Every normalized representative and its multiplicity can be checked against [the 2,910-row receipt](five.csv).

## Thirteen-symmetric inputs

An order-thirteen action has one fixed vertex and one thirteen-cycle. Any invariant matching would have to pair the unique fixed vertex with another fixed vertex. The thirteen factors therefore form one orbit. Writing the moving vertices modulo thirteen, normalize the starter matching to contain the edge from infinity to zero. Its other six pairs partition the twelve nonzero residues and use each of the six unoriented differences exactly once. The [enumerator](thirteen.cjs) finds 133 starters and compares the complete uncolored factorizations by vertex bijections. Its fourteen isomorphism types have group orders 13 ten times, 39 three times, and 156 once, agreeing with the published classification. Each of the four types with order divisible by three has a single conjugacy class of order-three subgroups, with thirteen subgroups in that class. [All fourteen representatives, full group orders and literal generators](thirteen.json).

Each of the three order-39 cases has 1,944 relative Steiner 13-system markings for this action. The order-156 circle factorization has 486. The different normalizers are important when an order-thirteen symmetry of the factorization may be broken by the subsystem or exterior incidence. A nonidentity order-eleven vertex permutation would fix three vertices but would fix at least two factors, which cannot match an odd number of fixed vertices. The remaining odd primes on fourteen points are three and seven. The [four seven-symmetric models](../order-seven-factorizations/README.md) have a separate literal reconstruction.

```sh
node five.cjs > /tmp/five.csv
cmp five.csv /tmp/five.csv
node thirteen.cjs > /tmp/thirteen.json
cmp thirteen.json /tmp/thirteen.json
```
