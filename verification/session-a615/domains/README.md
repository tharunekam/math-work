# Bounded distant-domain diagnostic

Status: numerical diagnostic only. The new `domains` negative leaves are not implemented or proved sound in the Lean certificate checker.

The three C++ variants are preserved with exact source SHA256 and results in `comparison.json`. The inherited top-level parser and all existing branching remain unchanged; only an additional negative predicate is used. This is research evidence, not a checker receipt.

Compile a chosen variant with:

```sh
c++ -O3 -std=c++17 sym_domains_v2.cpp -o sym_domains_v2
```

The measured bounded comparison uses mask 4680 or 4681 and the fixed six-yes branch prefix:

```sh
CAGE_TRACE_PREFIX=YYYYYY CAGE_MAX_SECONDS=20 ./sym_domains_v2 4680 1000000 - extras propagate
CAGE_TRACE_PREFIX=YYYYYY CAGE_MAX_SECONDS=20 ./sym_domains_v2 4680 1000000 - extras domains
```

The extra-first baseline full 4681 count 3,774,583 is independently present in inherited `search/sym-propagated-bins.jsonl`. Its later 3,260,635 entry belongs to a different branching choice and was not used as an unmatched baseline here.

## Findings

The complete v1 mask4681 run reduced 3,774,583 nodes to 1,763,325 but nearly doubled wall time. On prefix Y^6, v2 reduced 4680 from 175,969 to 24,739 nodes and 4681 from 63,715 to 14,059 nodes. V3 raised the feasible-set enumeration cap from 12 to 22 and the propagation cap from 4 to 16; it gave exactly the same two node counts while making both runs much slower. These measurements do not justify another large search or establish the desired 100x improvement.

## Intended mathematical invariant

For each center, actual distant vertices form a four-element subset of the complement of its marked radius-four ball and contain the complement of its upper radius-four ball. Local feasible families retain only four-subsets whose marked collinearity edge count stays below the inherited maximal-root threshold. Family unions bound possible distant vertices; intersections bound mandatory ones. The actual distant relation is symmetric, so exclusions and forced memberships propagate to the transposed row. For maximal tail count 5, marked double entries of DB are additionally required to be a partial permutation relation.

This invariant motivates the prototype. No claim of formal soundness is made until every ingredient, the finite-family predicate, and the state transition are proved in Lean.

## Transport and interval experiments

The later V4-V9 series additionally enforces local consequences of the identity DB = BD′. See `transport-comparison.json` for every recorded decision path, timing, count and precise formula. Each tested mask kept the same six initial split decisions as the extra-first baseline. The best node counts on those two specific prefixes were 975 instead of 63,715 for 4681, and 4,469 instead of 175,969 for 4680. V9 brought no further node reduction, and V8 was slower than the unmodified baseline on both samples despite its smaller search tree. No full runs were made for these later variants.

Rebuild exact source version 8 and evaluate the same 4680 prefix:

```sh
python3 render_transport.py 8 /tmp/sym_domains_v8.cpp
c++ -O3 -std=c++17 /tmp/sym_domains_v8.cpp -o /tmp/sym_domains_v8
CAGE_TRACE_PREFIX=YYYYYY CAGE_MAX_SECONDS=20 /tmp/sym_domains_v8 4680 1000000 - extras domains
```

The renderer applies local text patches to the preserved V2 file and verifies SHA256 at every intermediate version. The numerical search is separate from the formal implications in the helper files. No runtime or full-mask improvement is inferred from this bounded experiment.
