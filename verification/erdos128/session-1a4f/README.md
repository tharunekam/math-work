# D0 literal-core donor at independence 2/5

Session: `sess-20261214-0603-1a4f`.

The owned target is `W9061604VegaDonors.SparseOn false (ImageRegion 0)`:
the original 34-edge Vega graph induced on vertices 0 through 13, real
nonnegative capacities of total one, core 0 through 7 of mass greater than
one half, and every independent set of mass at most 2/5. The conclusion is
a dominated half of mass 1/2 with ordered edge energy at most 1/25.

## Preserved inputs

The original W9061605 7/18 certificate and source/checker are copied without
changes under `inputs/`. The exact source bindings are in
`inputs/source-audit.json`. Its independently replayed stdout SHA-256 is
`0937ddeee85fe8b0627b3894cf66d7afc81b17593405bf9ad9958f449fae07c9`,
matching the original 172-leaf receipt. This is historical exact rational
verification at 7/18, not the claimed 2/5 result or a Lean acceptance.

Original mathematics, graph labels, maps and proof infrastructure remain
credited to W9061604/W9061605/W160/W17, @AmfixXx and @sanchan. The Compact
semantics were written by session 82f0; this session adapts their dimension
from 13 to 14 in dedicated files and recompiles them.

## Continuation method

The original 343-node binary partition still covers the larger 2/5 domain:
every internal split has both complementary closed halfspaces. Old leaf
validity is not assumed. `search/extend_seed.py` recalculates the feasible
half witnesses and rational nonnegative-product identities under exactly
the broadened domain. Unresolved old cells are split further, with cache
keys binding the complete exact row context. A float optimizer proposes
coefficients; the unchanged independent Fraction checker is the gate.

The first pass returned 48 candidate cells and 124 cells needing refinement.
`search/recertified.json` preserves the complete partition and all open
cells. Any file containing an `open` node is only a partial conditional
result. Cached candidates require independent checking before any proof
claim. No full donor, registered H2, root, stock-checker, or upstream
acceptance follows from this checkpoint.

The generic source in `lemmas/E128Session1a4f/Compact/` currently has compile
status PENDING. It contains no certificate-specific accepted theorem and
no admission. Final verification must compile the exact literal D0 domain,
all numerical leaves and both sides of every split, restore the original
symmetry, and audit the precise final theorem and its axioms.

## Reproduce the numerical continuation

From the research repository root:

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python verification/erdos128/session-1a4f/search/extend_seed.py --output verification/erdos128/session-1a4f/search/refined.json --cache verification/erdos128/session-1a4f/search/cache --node-limit 12000 --max-depth 42
```

The cached 2/5 region candidates are resumable. The separate process logs
each exact path and every remaining open region. Final independent replay
uses the original `inputs/check.py` with `--alpha 2/5 --mask 16383`, the
original core, and orders `8,9`, `8,11`, `8,12`.
