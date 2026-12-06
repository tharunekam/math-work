# Full nine-factor coefficient SAT search

The circuit constructs all nine signed factors and their truncated convolution. Each coefficient is represented modulo a selected power of two. Constant propagation and shared Boolean gates reduce the generated CNF. The coefficient parity comes from the ordinary nine-part partition product.

Every SAT model is reconstructed as nine sign rows and multiplied again using JavaScript BigInt. The reader checks every circuit residue against that independent multiplication and reports the first coefficient whose absolute value exceeds one. A modular SAT result establishes a finite signing only when this exact replay succeeds.

An UNSAT result applies to the stated finite horizon and frozen prefix because every exact signing satisfies the modular constraints. These solver runs emit no kernel-checkable UNSAT proof object.

The source uses the MIT-licensed JSMiniSolvers distribution. The pinned original source and license are included under vendor. The driver changes the two asm.js heap defaults from 16 MiB to 128 MiB. The saved configuration records both source hashes and the exact replacement.

## Reproduction

Run the complete known certificate through the circuit and integer checker.

```sh
node global-sat-run.js 131 32 131 seed131-signs.json
```

Allow every sign above degree 117 to vary.

```sh
node global-sat-run.js 131 16 117 seed131-signs.json
```

Check the degree-132 modular obstruction for the specific frozen degree-119 prefix.

```sh
node global-sat-run.js 132 16 119 seed131-signs.json
```

The independent SAT enumeration gives normalized raw counts 1, 2, 6, 30, 80 and 634 at horizons one through six. These match the direct nine-row exhaustive search. The degree-131 extension returned an exactly flat signing. The frozen degree-119 extension through132 returned UNSAT, agreeing with the separate finite affine search.

The original infinite MO151173 statement remains open. The degree-131 Lean candidate has its own pending independent check.
