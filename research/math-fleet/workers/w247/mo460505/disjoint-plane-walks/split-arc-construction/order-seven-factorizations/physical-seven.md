# Seven-symmetric fourteen-point factorizations force a trivial marked stabilizer

In a Steiner 2-(66,6,1) design, suppose a maximal 27-point arc contains a marked thirteen-point Steiner subsystem. If the one-factorization on the fourteen remaining arc points admits any automorphism of order seven, the stabilizer of the marked arc is trivial.

The [four literal factorization types](README.md) include every order-seven action. The order-seven automorphism may break the marked subsystem and entire exterior structure. The [general marked-stabilizer theorem](../stabilizer.md) and [exclusion of involutions](../no-involutions.md) show that a nontrivial marked stabilizer would instead have an element of order three. The four factorization models each have one conjugacy class of such subgroups. Thus each relative marking of the two Steiner 13-systems has been included, independently of how the order-seven action affects it.

| Factorization | Relative markings | Candidate pencil orbits | Search visits | Largest case |
|---|---:|---:|---:|---:|
| 0 | 972 | 296,082 | 5,144,904 | 23,088 |
| 1 | 972 | 292,406 | 4,925,094 | 23,319 |
| 2 | 1,944 | 577,116 | 6,374,525 | 31,894 |
| 3 | 486 | 143,106 | 1,128,970 | 25,157 |

The 4,374 cases made 17,573,493 visits. None reached the three-million-visit limit and none admitted the 39 exterior pencils. The same necessary incidence conditions and proof of exhaustive branching are given in the [perfect-factorization argument](../order-three-factorizations/perfect-extensions.md). The fourth model is also covered by that theorem. The first three are nonperfect.

Run the following from this directory to regenerate [the exact case-by-case receipt](physical-seven.csv). In this implementation the residual demands use one representative of each orbit of arc triples, since the three pencils of every selected orbit give equal total counts on all translates. This includes the three individually invariant triples. The count of candidates is computed before every geometric search. The full ordered CSV has SHA-256 `60b4012c9f743a026d5eaac7d8055d202ef330e899f7e3bd41bf9ed1f99556ec`.

```sh
node ../prime-factorizations/mixed-replay.cjs classes.json census > /tmp/physical-seven.csv
cmp physical-seven.csv /tmp/physical-seven.csv
```
