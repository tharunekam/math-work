# Testing the twenty-one-run obstruction

## Model and exact question

Choose three disjoint finite subsets, called A, B, C, of one linearly ordered
set. Give every point a height in {1,…,K}. Reading their sorted union gives
a finite word of (owner,height) symbols. Conversely every such word is
realized on the finite interval of its positions. For each pair keep just
its symbols, break at every owner change, and take the maximum height in
each nonempty run. Demand the given sequence of heights and alternating
owners starting with the smaller owner. A triangle is a single word meeting
these requirements on AB, AC and BC. No maximum is taken across different runs.

The four-level test is the sequence of heights in the archived Schipperus
four-summand example:

    4 4 1 1 1 1 3 2 1 2 4 2 1 2 3 1 1 1 1 4 4

For positive calibration the three-level test is:

    3 3 1 3 2 3 1 3 3

This note studies the maximum-run abstraction. A proof about this abstraction
does not, by itself, show that every subset of the requisite ordinal type
must contain an edge, or identify the levels of the original tree coding.

## Finite invariant, unbounded word length

Each pair starts in state zero. Otherwise its state records the present run
index and one bit: has this run already attained its target height? A height
above the cap is illegal. Changing owners is legal only after the current
run has attained its maximum. The first owner, last run and direction are
all fixed. A point of the uninvolved owner leaves the state unchanged. One
symbol simultaneously updates the three pair states for the same physical
point. A triple is accepted exactly when all three have completed their
last run and attained its cap. The closure calculation includes self-loops
and imposes no bound on the length of a potential common word.

For K=4 the reachable set from zero has 1,780 states and 5,476 labeled
transitions with no accepting triple. For the nine-run K=3 calibration,
there are 474 states and 1,887 labeled transitions: a 19-point triangle
is stored verbatim in negative-pattern-receipt.json and independently
checked by explicitly projecting and grouping its letters. Replacing the
interior run maximum by its last-point height changes the model: even the
four-level pattern then admits a 36-point witness if extreme runs are
unrestricted. That witness does not refute the maximum-run result.

The general native invariant checker proves closure implies exclusion on
arbitrary inputs by list induction. It does not trust a Python search,
generator, or a list of purported successor addresses. See the latest native
receipt for the status of the concrete four-level certificate. The first
single-array kernel reduction was killed (exit −9); the addressable version
checks small blocks and stitches them by an explicit arithmetic partition.

## Three-level probes

Merge one adjacent pair among the four heights. Keep the first and last run
of each owner fixed. In the remaining 17 positions, change at most two
heights arbitrarily to 1, 2 or 3. Across all three collapse maps there are
1,662 distinct patterns. A second C++ search finds a triangle in every case,
after independently reproducing the four-level and nine-run calibrations.
It exploits the fact that a successful transition either fixes the state
or increases its encoded natural index. This finite neighborhood does not
exhaust the three-level patterns, and no partition conclusion follows.

## Reproduction

- python3 negative_pattern_dfa.py
- python3 generate_four_run_cert.py (repository checkout with the documented verifier layout)
- g++ -std=c++17 -O2 probe_three_run_patterns.cpp -o /tmp/w19-pattern-probe
- /tmp/w19-pattern-probe
