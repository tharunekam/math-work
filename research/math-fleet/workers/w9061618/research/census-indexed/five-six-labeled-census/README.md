# Exact counts of labeled linear families on twelve sites

A family is an unordered set of distinct 3-, 4-, or 5-site lines. Two different lines meet in at most one site. The sum of `binom(size, 2) - 1` over its lines is at most 23. The twelve site labels are fixed. Unused sites are permitted.

| Lines | Isomorphism classes | Labeled families | Distinct completions inspected per three-line orbit representative, summed over representatives |
| --- | ---: | ---: | ---: |
| 4 | 223 | 2,709,673,120 | 10,957 |
| 5 | 1,034 | 67,721,512,320 | 853,561 |
| 6 | 4,823 | 809,969,224,680 | 28,643,449 |

## Independent counts

1. For every listed representative, `labeled-orbits.mjs` tries every permutation of its rows and finds the lexicographically least sorted list of the twelve columns. Two families are isomorphic precisely when these lists coincide. The lists are distinct in each rank. The number of row permutations attaining the minimum is the number of induced row symmetries. Multiplying this by the factorial of the multiplicity of each column type, including the zero column, gives the full site stabilizer. Dividing 12! by its order counts the labeled copies of the representative. The program also counts marked largest lines in two ways, by adding them to every preceding representative and by marking them in each resulting family.
2. `marked-triples.mjs` constructs all three-line families directly from their Venn cells. The triple intersection has size 0 or 1. Each of the three pair-only cells has size at most one minus the triple intersection size. Once the three side lengths are specified, all singleton cells and the unused cell are determined. This gives 56 isomorphism classes and 60,889,675 labeled three-line families. For one fixed labeled representative of each class, the program tries every physical completion by one, two, or three lines, directly testing the pairwise and loss restrictions and visiting each unordered completion once. Multiplication by the orbit size counts pairs consisting of a labeled family and a distinguished three-line subfamily. Every family of rank r contains exactly binom(r, 3) such subfamilies. Dividing gives a count independent of the later census tables.
3. `direct-small-support.mjs` enumerates every legal family through six lines on seven, eight, and nine labeled sites directly. The replay compares its results separately for every support size against the twelve-site counts.

Both twelve-site methods agree separately for every triple/quadruple/quintuple count and support size, spanning 40 strata at four lines, 34 at five, and 26 at six. The JSON includes the number for every fixed support, the stabilizer-order spectrum, the two-sided largest-line count, and each small-host check. For example, exactly 24,700,086,180 five-line and 431,852,236,200 six-line families use all twelve labeled sites.

For any fixed set of s labeled sites, the coefficient `familiesOnExactlyTheseSites[s]` counts families with that exact support. Select the support to evaluate the number on n labeled sites having at most twelve occupied sites: sum the corresponding coefficients times binom(n, s).

## Replay

The two original compressed witness tables are present in `five-six-physical-extensions` on the same working-repository branch. Starting at the repository root:

```sh
root=research/lefttosolve/Erdos19.erdos_19
node "$root/five-six-labeled-census/replay-labeled-census.mjs" "$root/five-six-physical-extensions" > /tmp/erdos19-labeled.json
diff -u "$root/five-six-labeled-census/labeled-census.json" /tmp/erdos19-labeled.json
```

The marked-three-line count and the direct small-host check consume no census input.
