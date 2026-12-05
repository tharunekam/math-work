# Finite-field checks for exceptional points of the H15 Sidon witness

The H15 witness has 32,769 integer marks. Its SHA-256 is `2820827e4b091f880ec9cfbd64791cc1f53ac7c591780bd41df99107536a47c8`. The graph modulo $p=33287$ uses generator 5, multiplier 260369759 and rotation 561517773. One integer lift per occupied field label gives a set $R$ of 32,527 regular marks. The other 242 marks form $E$.

The complete Python test stores one key for each of the 29,403 unordered exceptional sums. It tests cross-type collisions without a table indexed by each of the 7,871,534 mixed pairs. The four Lean files are research drafts. Their pinned elaboration and kernel checks are pending. The integer receipts in this directory report Python results.

| Types of potentially equal sums | Number checked on H15 | Test |
| --- | ---: | --- |
| Two exceptional sums | 29,403 sums | Insert each unordered exceptional pair, including doubles, into a dictionary keyed by its sum. |
| Two mixed sums with different exceptional endpoints | 29,161 gaps | Recover the only possible ordered pair of regular labels from the exceptional gap. |
| An exceptional sum and a mixed sum | 7,115,526 candidates | Subtract an exceptional mark from each exceptional sum and check the integer lift table. |
| An exceptional sum and a regular sum | 29,403 totals | Recover regular labels from the discriminant and check their integer lifts. |
| A mixed sum and a regular sum | 7,871,534 totals | Apply the same discriminant and lift test. |

The regular graph argument covers the 529,019,128 regular pair sums. Together these cases check the Sidon property, including doubles, for all 536,920,065 unordered input pairs. The comparison counts in the table measure different tests and overlap as counts of input sums.

## Recovering a positive difference

Let $v$ be the inverse multiplier. For regular marks $x=y+\delta$, let $A,B$ be the labels of $x,y$. The graph congruences give $A=B+v\delta$ and $A=BQ$, where $Q=g^{v\delta}$ in the field. If $Q=1$, label injectivity would give $x=y$. For $Q\ne1$, the only candidate is $B=v\delta/(Q-1)$ and $A=B+v\delta$. Lookup of both labels and comparison of their actual integer lifts detects representations of the exact positive gap. Each exceptional gap needs one such query. W96FieldDifferences.lean gives the Boolean test and its soundness proof. W96SparseUnionChecks.lean assembles the pair types using the existing W96SidonUnion.sidon_union_iff criterion.

## Smaller checks for the same integer witness

Write $C$ for the additive field coordinate and $D$ for the exponential coordinate of a fixed exceptional mark $e$. If $e+x=a+b$ with three regular marks of labels $X,A,B$, then $A+B=C+X$ and $AB=DX$. Thus

$$
 (A-D)(B-D)=D(D-C).
$$

For $C\ne D$, the fact that $D\ne0$ ensures $A\ne D$. One lookup of the reciprocal of $A-D$ gives the only possible $B$, and $X=A+B-C$. Evaluating with $A\le B$ on the 241 off-graph marks gives 3,921,731 unordered field candidates and 3,738,782 integer comparisons after missing labels are discarded. All reject the prospective equality. The single exceptional mark with $C=D$ is a second lift of a retained label. Unordered-label recovery then makes one regular output equal to $x$, and integer-sum equality would make the other equal to $e$. W96FieldHyperbola.lean records both arguments.

For the three-exceptional case, fix $e$ and compare the sorted $E+E$ keys with $e+R$. Group consecutive keys by their insertion index in the sorted regular marks after subtracting $e$. The input produces 235,467 nonempty groups across all $e$. Alternatively, group $E+E$ keys into integer intervals of width $2^{22}$. H15 has 55 occupied intervals. The 13,310 translated rank intervals contain 338,407 candidate mixed sums, all of which miss the exceptional keys. The receipt records both measurements.

The integer sum of two on-graph marks determines their unordered pair of field labels even if a label has several integer lifts. The on-graph marks form a Sidon set exactly when each individual label fiber is Sidon and distinct fibers have disjoint positive difference sets. `W96MultipleLifts.lean` proves this equivalence under unordered-label recovery. H15 has 32,528 on-graph marks and only one positive difference inside a fiber.

## Reproduction

The commands below run from this directory. The referenced H15 JSON is part of the same research branch.

```sh
python3 verify_controls.py | diff - controls.json
python3 exception_types.py ../finite/H15/H15.json 33287 5 260369759 561517773 | diff - H15-types.json
python3 h15_feasibility.py ../finite/H15/H15.json 33287 5 260369759 561517773 | diff - H15-feasibility.json
```

The controls exhaust 4,096 small-set instances and compare the full Boolean verdict with direct integer enumeration. For each rejection they also check the two reported pairs. All five collision classes occur. The same control suite checks 254,880 positive-gap queries against exact ordered-pair enumeration, including 9,360 cases with $Q=1$. The three receipts bind the witness or checker inputs with SHA-256.
