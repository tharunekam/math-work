# Pruning the five-colorable census subtrees

Starting from all 4,823 six-line representatives, the search recovers every full-support family whose large lines require more than five colors. It compares the ten- and eleven-line results with the original kernel-certified tables and independently checks their complete colorings on thirteen sites.

| Large lines | Full-support families needing more than five colors |
| ---: | ---: |
| 6 | 1 |
| 7 | 48 |
| 8 | 367 |
| 9 | 620 |
| 10 | 5,401 |
| 11 | 2,494 |

## Why a subtree can be closed

The lines have sizes three through five. Distinct lines intersect in at most one site and the sum of `binom(size, 2)-1` is at most 23. The census adds lines in nondecreasing size. If the least possible new charge is s and current loss is L, at most floor((23-L)/s) additional lines can occur. If the old rows admit k colors, one unused color per new row colors every completion of length at most 5-k.

For a fixed old coloring, each future line has a list of colors whose old lines it misses. For each subset S of the five colors, the checker rules out a mutually compatible collection of |S|+1 future lines whose lists are all contained in S. It uses the remaining loss budget and direct pairwise intersection tests. Hall's theorem then assigns distinct colors to all future lines in every completion.

At rank nine at most two new lines fit. The search enumerates the proper partitions of the old rows into at most five colors, with colors numbered in order of first use. One new line fits an old coloring if its available list is nonempty. Two new lines fit if both lists are nonempty and either the lines are disjoint or different colors can be chosen from their lists. The only forbidden case with both lists nonempty has two intersecting lines with the same singleton list. The old coloring may vary between completions. A completion left uncovered after all old partitions requires more than five colors. Only completions using all twelve sites enter the terminal tables.

Identical old incidence columns can be permuted without changing the old family. The search first normalizes the new rows under these permutations, then applies the authenticated W632 canonicalizer. Its pruning lower bound fills the r unassigned incidences of each column with the r least significant remaining bit positions of their row-color group. Sorting these lower bounds gives a componentwise lower bound for the sorted column signature. A branch whose bound is at least the incumbent cannot improve the key or change its first minimizer.

## Counts and comparison

The single-coloring method closes 4,475 six-line subtrees. Of these, 1,962 admit further legal lines and account for 69,425 physical seventh-line extensions. The search reaches 9,549 seven-line, 46,720 eight-line and 156,960 nine-line geometries. At rank nine, 129,417 subtrees close using one old coloring. The adaptive method covers every completion of another 8,351 parents, checking 6,985,722 one- and two-line configurations. A further 2,464 parents are discharged for the full-support target.

Among the remaining parents' physical completions, 12,431 singletons and 204,039 pairs are hard and have full support. Normalization by identical old columns reduces these to 10,464 singletons and 164,270 pairs for full canonicalization. The distinct 5,401 and 2,494 outputs match both original tables exactly. The independent verifier reconstructs the remaining uncovered pairs on thirteen sites and checks 437,886 stored line colors.

## Replay

From the working-repository root:

```sh
root=research/lefttosolve/Erdos19.erdos_19
here="$root/survivor-subtree-pruning"
out=$(mktemp -d)
node "$here/replay-pruned-ranks.mjs" "$root/support-twelve-census-induction/sources/w632-original-enumerate.mjs" "$root/five-six-physical-extensions/rank-6-witnesses.json.gz" "$out" > "$out/pruned-census.json"
diff -u "$here/pruned-census.json" "$out/pruned-census.json"
python3 "$here/verify-original-families.py" "$out" "$root/support-twelve-kernel-colorings" > "$out/table-verification.json"
diff -u "$here/table-verification.json" "$out/table-verification.json"
```

The ordered rank-six source table and archived color proofs are existing inputs on the same branch. The reported classification is a finite computational result.
