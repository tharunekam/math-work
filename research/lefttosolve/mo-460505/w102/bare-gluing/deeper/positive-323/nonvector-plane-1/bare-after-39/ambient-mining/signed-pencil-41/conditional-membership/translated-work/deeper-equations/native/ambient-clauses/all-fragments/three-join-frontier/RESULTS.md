# Three-line obstructions in specimen 323

Of the 513,500 pairs of native tables on marks 19 and 33 that passed the previous tests, **74,952 further pairs are impossible**. Exactly 438,548 pass the recorded three-line test. These pairs occupy 513 original rows on mark 19 and all 1,648 original rows on mark 33. The existence of an ambient completion remains open. [Complete residual and range counts](all-three-pairs-audit.json)

Each certificate starts with a class already marked inside a plane and ends with a class already marked outside. Each of three intervening lines has an anchor in its marked plane. The other two points must have equal plane membership. Exactly 3,185 of the recorded contradictions require two distinct signed families and 6,550 require three. In 6,307 paths the lines lie in more than one marked plane. Independent replay reconstructed all 29,205 signed lines in ternary coordinates and checked the identifications between their endpoints. [Signed family index](signed-9735.json) · [Physical and native-pair verifier](../audit-three-join-pairs.py)

The earlier domain contains 515 mark-19 rows in increasing original ID order. Each holds 206 little-endian bytes indexing the 1,648 increasing mark-33 row IDs. For every proof the independent verifier constructs the forbidden signed conjunction, finds every remaining pair that carries it and checks the producer's newly removed count. It also compares all 106,090 bytes of the residual bitmap, whose SHA-256 is `b80f5c3669aaaad4b54dd9332211eb2a9cb9b13ce482c45856f06f75f1b9aeb7`. [Search over all 3,481 original fragments](../three-join-pairs.cpp)

## Reproduction

Run these commands from this directory. The variable `work` points to the signed-incidence directory from the preceding census and contains `physical-6118.bin`, `export.groups` and the original `native.bin`. The preceding coverage receipt supplies the input frontier. [Original 59,984-row native bank](https://github.com/tharunekam/math-work/tree/ca7c5b3516904d76558653f8c5019f88a35cb8e8/research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native) · [Starting census](../coverage.json)

```sh
python3 restore.py "$work"
cp ../coverage.json "$work/census-all.json"
python3 ../audit-three-join-pairs.py "$work" 3481 "$work/independent-three-line-audit.json"
```

The archive keeps the first certificate that excludes at least one pair still present at that point. Its five shards decode to 506,220 bytes of 52-byte records. The SHA-256 of their concatenation is `094e5c4a0c3cd7dcf51642cc8e0aaef0aed847151e348035b6efb2c037a5ff7f`. Each record names the three signed families and gives their concrete planes, anchors, endpoints, axes and sums. [Lossless archive decoder](restore.py)

Mark 19 row 4225 is impossible on its own. Its entries on axes 112 and 1040, respectively 1148 and 135, violate the path through fragments 28, 28 and 155. The official Lean 4.33.1 kernel checked this incidence implication using `propext`. The physical ledger supplies the marked hypotheses in the Lean theorem. [Lean source](../Native19Row4225.lean) · [Physical certificate](../row-4225-physical.json)
