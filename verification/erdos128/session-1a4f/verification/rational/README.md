# Exact rational replay for the full-cap D0 candidate

Session: `sess-20261214-0603-1a4f`.

This directory contains a separate rational replay of the D0 certificate
at independence cap 2/5. A successful replay proves the rational polynomial
identities and exhaustive coverage used by that certificate. It is not a
Lean, registered-checker, upstream-acceptance, or whole-Erdős-128 verdict.
The authoritative run outcome is the machine-readable `verdict.json` in
each attempt directory.

## Recorded result

`attempt01` passed the unmodified original checker with exit code zero in
194.05 seconds. The frozen 7,365,135-byte certificate has SHA256
`ed9dc7db9b51b3606e264586256c94ea2a9a6d721ee5a0d4a523e2f5467c4a58`.
It contains 1,529 verified rational leaves, 171 retained original splits,
1,357 additional splits, and zero OPEN leaves. Every original seed region
and both children of every split were preserved. The independence cap in
this run is exactly 2/5. Its repository base commit is
`054d3f13d80b9859cacafd919109bc2f60791f3b`.

The recorded full packet has maximum tree depth 32, 114,459 product terms,
and 17,476 half candidates. These counts describe the checked rational
packet; its corresponding Lean source still has a separate formal gate.

## Full packet replay

The input checker is the unchanged
`verification/erdos128/session-1a4f/inputs/check.py`, SHA256
`7886d71fc63f22ffa362ef4e2d4b7b68960c57791c5562d4ed886474143f41ff`.
Its graph source `inputs/verify.py` has SHA256
`999f143e0da191a362ced91f11a8b7e061bd3021fb5f05aefcd4da1b455fb9cd`.

The replay freezes the exact candidate bytes as `certificate.json` in an
otherwise empty attempt directory. It runs the original checker with:

```sh
python inputs/check.py --certificate certificate.json \
  --mask 16383 --heavy 0,1,2,3,4,5,6,7 --alpha 2/5 \
  --order 8,9 --order 8,11 --order 8,12
```

The runner records the full actual command with absolute paths, interpreter
version, source hashes, repository base commit, certificate hash, original
stdout and stderr, timestamps, and exit code. It cross-checks the returned
domain and certificate hash against its frozen input. `SHA256SUMS` binds
all recorded attempt files.

Run from the math-work repository root:

```sh
python verification/erdos128/session-1a4f/verification/rational/replay.py \
  --repository . \
  --certificate verification/erdos128/session-1a4f/search/refined.json \
  --output verification/erdos128/session-1a4f/verification/rational/new-attempt
```

The additional `partition.py` audit is a byte-preserving copy of the
strict partial-packet auditor. This runner uses only its JSON and tree
validation, and rejects every remaining OPEN node. It does not use the
auditor's modified partial-leaf traversal for the full rational verdict.
The algebra is replayed by the original, unmodified checker.

The structural audit verifies that all 172 original seed regions remain
present, all 171 inherited split nodes retain their exact normal and
threshold, every refinement has both complementary children, and all
leaves have the required exact shape. It rejects duplicate JSON keys,
nonfinite JSON values, Boolean values disguised as integers, unknown
node tags, malformed coefficient lists, and non-string rational values.
Its leaf count is checked against the unmodified checker's output.

The seed is used solely to fix an exhaustive partition. Its old cap 7/18
is not imported as a hypothesis of the new leaf algebra. All new leaf
algebra is checked at cap 2/5. The decoded immutable seed has SHA256
`d3afdb10d42d63e2cf24b5387697ef7cf86dfcceb37f1a32577a4c2f4506b1e4`.

## Meaning of the exact algebra

Each leaf has nonnegative affine normals derived from coordinate
nonnegativity, the 18 maximal-independent-set inequalities at 2/5, core
mass at least 1/2, the three orientation inequalities, and the complementary
split inequalities on its path. Total weight one homogenizes the affine
forms. Every product multiplier is a nonnegative rational number.

Each candidate half keeps an indicated subset of coordinates at full
weight, gives one additional pivot the amount needed to reach 1/2, and
sets the remaining coordinates to zero. Exact linear dual certificates
prove that the pivot amount lies between zero and its available weight.
The checker expands the actual ordered edge energy, including the factor
two for undirected edges.

The nonnegative weighted mixture of candidate energies has total mixture
weight exactly one. Subtracting this mixture and the certified nonnegative
products from 1/25 leaves a quadratic polynomial with nonnegative monomial
coefficients. Thus at least one feasible candidate half has energy at
most 1/25 on that leaf. Both children at every split cover their parent,
so a complete tree covers the oriented domain. The original checker also
checks the four graph/core-preserving symmetries that justify arranging
weight 8 as a maximum of its orbit `{8,9,11,12}`. Formal Lean integration
must supply these same semantic and symmetry links.

## Optional C5 neighborhood certificate

`optional-c5/` preserves an independent small conditional result. For the
original D0 graph, cap 2/5, nonnegative normalized weights, and core mass
at least 1/2, it adds the explicit extra hypothesis

`sum_{i outside {0,3,6,10,11}} w(i) <= 1/10`.

No orientation assumption is used. The exact certificate has 45
nonnegative-product multipliers and 19 feasible half candidates. A separate
standard-library Fraction checker verifies the capacity duals, mixture
mass exactly one, and every quadratic coefficient; 17 monomial residuals
are positive. Its certificate SHA256 is
`79f2eedf50658ee3526caff4a8b4b9b1b5f656abfb29c1b20ac8aaee2c09e133`.

Run inside `optional-c5/`:

```sh
python corner_check.py --graph-source original-verify.py
```

`d0-c5-corner-receipt.json` records the exact successful replay and checker
hash. `original-verify.py` is the immutable original donor graph source,
SHA256 `28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667`.
The archived `corner_exact.py` records the original numerical discovery
script and its source path; the exact checker does not import numerical
search code or use floating point arithmetic. This optional neighborhood
result is separate from the complete tree and is not a full donor claim.

## Compressed durable inputs

The byte-identical checked packet is stored as `attempt01/certificate.json.gz`
and `../../search/refined.json.gz` with deterministic gzip metadata. Before
replaying the receipt hashes or running the commands above, reconstruct the
original bytes with:

```sh
gzip -dk verification/erdos128/session-1a4f/search/refined.json.gz
gzip -dk verification/erdos128/session-1a4f/verification/rational/attempt01/certificate.json.gz
```

The original unmodified `SHA256SUMS` refers to the decoded certificate bytes.
The compressed input SHA256 is
`a91ad8d4d8c8203e6f89d1d5bba10e5c120f11b7fbec0782435cf10d96e1b294`.
All original stdout/stderr and machine receipts remain unmodified.
