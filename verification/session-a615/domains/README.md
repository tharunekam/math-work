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
