# Compact Lean source variant

The sparse certificate can be rendered into a single 54,155-byte Lean source. Its 6,908 accepted basis positions are encoded in 172 groups with at most 64 gaps each. The source proves membership of each retained position by comparing the explicit basis with the bitset generated from the selected totient inputs. The ordinary replay checks the exact million-case numerical assertions.

The original checked-in fork proof and its existing checker roles retain their own hashes. This optional variant still needs its own Lean run before any formal acceptance can be attributed to it.

```sh
node thin-bases.cjs reduced-witnesses.json basis.bin
node render-thin-basis.cjs ORIGINAL.lean reduced-witnesses.json basis.bin compact.lean
```

The renderer requires original source SHA-256 `6fabe5e3da35ec3b96fb4319008e141110b29b1317ee40448bf03a454aa6842f`. The expected compact source SHA-256 is `b36d79016984be044798b255a832ac980360e8369c4b493235d42ef7096b550e`.
