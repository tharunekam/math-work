# q0_axis0 soundness check

This request asks Lean to verify that every Boolean assignment satisfying the 629 saved q0_axis0 clauses has signed boundary sum 25. It requires all six modules and all 64 distinct axiom reports. The five dependency modules contributed 54 reports in Signed V2 run 47267141299. The ten theorems in Q0Axis0Soundness35Review await their first hosted check.

## Mathematical scope

The input is the sum of 49 literal occurrences over 43 variables. A negative literal contributes one when its variable is false, and a repeated occurrence contributes each time it appears. Base rows 62339 through 62961 encode 46 gates. The six unit clauses in rows 62962 through 62967 set the binary output to 25. The candidate links the gate arithmetic to the saved clauses and proves the implication from clause satisfaction to the stated sum.

The source packet includes an independent parse of all 629 rendered rows and all 46 gate tuples, with hashes of the generating evidence. Here, the source manifest, the recorded data check, the signed inputs, the block and the independent source review are bound to the candidate bytes. Constructing a satisfying auxiliary assignment and establishing physical input meanings are separate obligations.

## Evidence and execution

SignedGateAssembly35Review is the candidate's sole import. The five dependency sources match their successful Signed V2 compilation exactly. Successful Weighted V4 run 47289533678 supplies the runtime baseline and a precedent for the staged clause-equality proof. Its cross-count theorem is outside this request. Both prior receipts, recovery records and artifact integrity reports are included under `reference/`.

Each run compiles the six modules from source and audits the complete ordered declaration list. Acceptance requires successful module and audit compilation, verified inputs, exactly 64 distinct reports and allowed axioms. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Failures can produce diagnostic reports for the successful subset.

The new module has a 300-second cap. The source phase has 1,320 seconds and the audit has a 180-second reserve within one 1,500-second window. The compile container has 6g memory, two CPUs and disabled networking. The dedicated workflow is `.github/workflows/c3333-q0-axis0.yml`, under the name `C3333 quadrant signed counter` and group `c3333-q0-axis0-53e3f53c6189`. Its receipt and artifact steps preserve failed executions for inspection.

The focused offline packet check is `python3 -B review/static_check.py --packet . --check-manifest` from this directory in the prepared workspace. The packet's static result records preparation only. An actual hosted receipt and artifact are required to establish the conditional helper result. The complete A214294 target remains open.
