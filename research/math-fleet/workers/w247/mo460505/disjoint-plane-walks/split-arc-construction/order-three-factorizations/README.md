# One-factorizations available to an order-three marked split arc

A nonidentity stabilizer of a marked 27-arc and its Steiner subsystem of size 13 must have order three. On the fourteen points outside the subsystem its generator has two fixed points and four three-cycles. The following independent reconstruction enumerates one-factorizations on those fourteen points together with the specified action. It also supplies the physical inputs for testing which one-factorizations support all of the exterior pencils.

| Objects counted | Count |
|---|---:|
| Invariant one-factorizations with a prescribed group and prescribed fixed matching on labelled vertices | 432,231,552 |
| Invariant one-factorizations with the same prescribed group and an arbitrary fixed matching | 11,670,251,904 |
| Isomorphism classes with a marked generator | 9,008,560 |
| Isomorphism classes with a marked cyclic subgroup | 4,507,098 |
| Subgroup-marked classes that are perfect one-factorizations | 17 |

The full classification of unmarked one-factorizations of the complete graph on fourteen vertices is due to Kaski and Östergård. Their Table 4 counts marked incidences for this exact order-three action. The factor-label and vertex-label conversion below recovers their published number exactly. Seah and Stinson's Table 4, case 11, gives 17 nonisomorphic perfect one-factorizations admitting this symmetry. Dinitz and Garnick's complete enumeration gives 23 perfect types in all. The distinguished-generator and distinguished-subgroup columns in the present calculation specify the symmetry data retained by the construction. [Kaski and Östergård](https://arxiv.org/pdf/0801.0202) · [Seah and Stinson](https://doi.org/10.1090/S0025-5718-1988-0929557-1) · [Dinitz and Garnick](https://site.uvm.edu/jdinitz/files/2021/04/per14.pdf).

Label the points by the residues modulo 13 and infinity and take the generator g to multiply by 3 while fixing infinity. The matching containing the edge between 0 and infinity must be fixed. Conversely every invariant matching contains that edge. It pairs up the four moving vertex orbits in two pairs, each with one of three relative phases. Thus exactly 27 invariant matchings are possible, all equivalent under relabelings commuting with g. Fix the matching pairing each nonzero x with −x.

The remaining 84 physical edges give 28 three-element orbits. A moving matching and its two translates share no edge precisely when its seven edges lie in distinct edge orbits. The [generator](input.py) constructs 17,280 such matching orbits with 7,288 distinct seven-element edge-orbit supports. A factorization is an unordered choice of four matching orbits covering all 28 edge orbits.

For the generator-marked enumeration, the centralizer of g on all fourteen vertices has size 3⁴·4!·2=3,888. Fixing our chosen invariant matching divides by 27, and g itself fixes every matching orbit, giving the effective 48 cosets. For the subgroup-marked enumeration we may also reverse the generator, giving 96 cosets. For each permutation the [Burnside calculation](burnside.cpp) groups the 17,280 choices into cycles. A cycle can occur in a fixed factorization only when it has at most four members with disjoint supports. It remains to cover the 28 edge orbits using such cycles whose lengths sum to four. Two-seven-support unions handle the four-singleton case by pairing in all three ways, and the remaining integer partitions of four use direct complementary-mask counts. The identity fixes 432,231,552 factorizations. The [complete fixed-point record](burnside.log) gives the table above. Of the 9,008,560 generator-marked classes, exactly 5,636 are isomorphic to the same factorization with the generator inverted.

There are 14!/(2!·3⁴·4!·2)=11,211,200 choices of such a cyclic subgroup on fourteen labelled points. Consequently 432,231,552·27·11,211,200·13! equals 814728009186504568995840000, the Kaski–Östergård Table 4 entry for one fixed matching and two fixed vertices.

For perfectness, the union of every two distinct matchings must be Hamiltonian. Test this for each orbit against the fixed matching and internally, then test cross-orbit pairs. Four mutually compatible orbits give a perfect one-factorization. The [separate enumeration](perfect.cpp) finds 5,472 individually eligible choices and 888 actual normalized factorizations. Canonicalization under the 96 cosets gives the [seventeen physical representatives](perfect.log). This last output retains concrete matching-orbit indices for each representative.

```sh
python3 input.py > /tmp/c3-factor-input.txt
c++ -O2 -std=c++20 burnside.cpp -o /tmp/c3-factor-burnside
c++ -O2 -std=c++20 perfect.cpp -o /tmp/c3-factor-perfect
/tmp/c3-factor-burnside < /tmp/c3-factor-input.txt > /tmp/c3-burnside.log
/tmp/c3-factor-perfect < /tmp/c3-factor-input.txt > /tmp/c3-perfect.log
cmp burnside.log /tmp/c3-burnside.log
cmp perfect.log /tmp/c3-perfect.log
```
