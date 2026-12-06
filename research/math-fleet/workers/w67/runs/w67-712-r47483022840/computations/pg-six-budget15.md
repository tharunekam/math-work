# Conservative six-subset screen at old-extra budget 15

The ten-defect joint cap exclusion bounds the number of noncollinear old triples by 15. Every six-subset of a feasible ten-defect mask must have its relaxed old five-row covering feasible with at most 15 extras: reinstating omitted PG triples can only remove residual old five-rows. Thus six-defect classes proven impossible at this budget may be discarded, while all feasible and resource-cutoff classes must remain.

The previous budget-14 source was executed unchanged at budget 15 with a per-orbit node limit of 10,000. It enumerates all 20,358,520 six-subsets using the combinatorial rank, marks their orbits under the 5,616 projectivities, and checks the 4,178 orbit representatives. Each residual row is an old five-set whose PG triples are all missing. The old extras are projected onto these rows; equal or dominated projections can be replaced by a single maximal projection, since the relaxation cares only about coverage and the number of chosen extras. Top-gain and disjoint-row packing are necessary bounds, and branching on a residual row with all non-dominated covering projections is complete. Cache entries are only proven failures. The node cutoff yields unknown, never impossible.

Actual summary:
```
budget=15 limit=10000 classes=4178 total=20358520 excluded=2731 feasible=561 unknown=886 exlabels=13593268 flabels=2586948 ulabels=4178304 nodes=17281172
```
The hereditary roster retains 1,447 classes, representing 6,765,252 labelled six-subsets. This is a conservative partial screen, not a full ten-defect exclusion. Future extension must retain all 886 unknown classes unless separately excluded by a sound check.

Compiler g++ (Debian 14.2.0-19) 14.2.0. Compile: g++ -O3 -march=native -std=c++17 six-budget.cpp -o six-budget (exit 0). Run: timeout 70 ./six-budget 15 10000 > six-budget15.stdout (exit 0). Source Git blob 2b5d47ae5b99c67b7e95f35053d0c931cb3b7f16, SHA-256 c0a793e911aeebc7210b4122e921396a22e8ede7abffb5caed34f0c8b91814e8, identical to the earlier budget-14 source. The full actual stdout (1,448 lines, 76,082 bytes) is losslessly archived as pg-six-budget15.stdout.bz2; decompress with bzip2 -dc. Raw stdout Git blob f32053bcd3082cdeb6cc7d96eacf6be44393f6cb and SHA-256 b1835f5f4ede5a6b7f2d24a3096fc87dcd42864b9b490ca5ad7cd31d2b5e0ef4. Bzip2 archive Git blob 2f0711d03dab7f7de93a4255f9e15dc0345d4746 and SHA-256 88abed6e7a1411eae8e40d45cb8bbf0faf001326e0e74e0a976730c0e10fab41. The uploaded compressed Git blob matched the locally executed archive hash.

No Lean finite enumeration audit, unrestricted extremal bound, explicit density or root theorem is asserted.
