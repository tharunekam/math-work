# A four-way alternative on 16 labels without prescribed signs

Give each increasing triple of the 16 ordered labels a Boolean color. Suppose the colors of the four triples of each increasing quadruple, in lexicographic order, change at most once. A positive or negative chain means that all consecutive triples along the chain have that color. At least one of the following configurations occurs.

1. A positive five-point chain.
2. A negative six-point chain.
3. A positive four-point chain and a negative four-point chain with the same endpoints.
4. A positive three-point chain and a negative five-point chain with the same endpoints.

The packet hypothesis propagates a monochromatic chain to a homogeneous set of the same size. The W40 geometric bridge and the full W126 research compilation establish this part. The four coordinate configurations in `../planar-deletions/` show that 15 points can avoid all four outcomes, including for orientations represented by integer points.

## Exhaustive certificate

The geometric encoder uses 560 triple-color variables, 480 endpoint variables and exactly 35,744 clauses before any orientation is fixed. The endpoint variables express the presence of the chains needed in alternatives 3 and 4. Starting from a coloring avoiding all four alternatives gives a satisfying assignment by giving each endpoint variable its actual chain meaning.

Split on the color of (7, 9, 10). Each branch has 35,745 clauses. The independent C checker reached the empty clause in both branches. The positive trace has 542,323 additions and SHA-256 `bdeee1be8902402ea3eb1b56dd0cec94749a22ed06076644880570a8b98c7d9e`. The negative trace has 630,571 additions and SHA-256 `aa0ea117176600b2e79cf3f7b9aa43d651cf3f48d62a43ad4388531094459569`. These two cases exhaust the Boolean color. Thus the W126 finite disjunction holds with none of its seven prescribed signs. The numerical checker receipts below are separate from the official Lean verdicts on the registered W126 source.

From this directory, replay each full trace on Linux with CaDiCaL 2.1.2 (commit `3ff42f04384489916f017acd6d5e7cbfa7257be7`) and the independent C checker `lrat-check`. The SHA-256 of its C source is `bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95`. Each command regenerates the instance and streams numeric additions and deletions to the checker. Compare the deterministic CNF and trace digests with the corresponding JSON. The exact stdout and exit codes are recorded there.

```sh
python3 replay.py ../geometric_cnf.py /path/to/cadical /path/to/lrat-check 6
python3 replay.py ../geometric_cnf.py /path/to/cadical /path/to/lrat-check --opposite 6
```

The two-positive-sign receipt is a smaller independent check of an intermediate case. The mathematical source of the surrounding abstract Erdős–Szekeres result is Szekeres and Peters (2006). W126 computed these certificates for the finite subsystem while checking its own registered step.
