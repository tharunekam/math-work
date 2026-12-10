# Prospective authentication of the full registered H3 run

Status: prepared before acceptance. Run 48448417373 remains pending; this document is not a passing receipt.

## Immutable execution inputs

Repository: tharunekam/math-work. Research head7632142384840badd1a2965142afc96a40834bce.
Workflow: .github/workflows/erdos1052-h3-numeric-primes.yml (blob a800cd3deebb536bd7946a73d1e6d99736a35bb6).
Runner: verification/erdos1052/witeg-forest/numeric-primes-58f9/stock.sh (blob 79aaee37bd42c641e4509e53f1868b1390123976).
Original stock checker at base 679604ac18d66967a381c1e89c5b0d2c67712bf9: blob 84414348e06261a37e47ac0973cc387e8e8ec182.
Original guard: blob b706f59bb5a3532a0bbff16dc0ca4003d4095aa2.

Authenticate the actual run attempt, job, artifact ID, artifact name numeric-h3-primes-48448417373-<attempt>, metadata digest and downloaded archive bytes. Do not publish temporary signed download URLs. Upload runs with if:always(), so artifact existence is not success.

## Expected successful-path result files

- ancestor-native-manifest.json
- ancestor-no-build.log
- ancestor-stage.log
- ancestor-warm-exit.txt
- ancestor-warm-resources.txt
- ancestor-warm.log
- cache.log
- checked-commit.txt
- checker.stderr
- checker.stdout
- command.txt
- diff.txt
- exact-source-binding.json
- exit-code.txt
- lean-version.txt
- lint.json
- prime-cases-axioms.log
- prime-cases-compile.log
- prime-cases-kernel.log
- research-commit.txt
- runner-resources.txt
- sha256.txt
- upstream-commit.txt
- verdict.json

Some logs may legitimately be empty. Missing later files identify incomplete phases.

## Source identity

Require research-commit.txt=7632142384840badd1a2965142afc96a40834bce and upstream-commit.txt=679604ac18d66967a381c1e89c5b0d2c67712bf9.
The exact-source-binding must bind checked tree 846df36de296f46a9c2b66673709da23f4107d16, candidate blob 9e292f19a977978d8dc4a9fc75222d7b44f4ad1a, SHA256 8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399 and 497371 bytes.

The actual checked-commit.txt must equal observed_checked_commit. It need not equal historical reference_checked_commit315678bc25db214915abf4dfe85d5440c4ffdcd9: the runner instead requires the same parent and full checked tree.
diff.txt must contain exactly one added file:
proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3.lean.

actual_source_files must cover the seven checker/catalog inputs and all nine full canonical ancestors. Compare recorded bindings with immutable Git source. Verify all package/compiler pins and stock Lake configuration94e8e9396fb97f4caddf22b62229cb1be95662aa5afec1345bd56694299e1a2c.

## Dependency setup

Require ancestor-warm-exit.txt=0, successful exact nine-source staging, the 9000-second normal native warm, the 300-second normal no-build/no-cache gate, and the manifest stage reached. The runner checks every trace has synthetic=false before writing the native manifest. The manifest records hashes, not trace contents. This phase is dependency setup only.

## Final proof verdict

Require all of:

1. The actual step "Warm exact ancestors and run the unchanged checker" finishes success.
2. command.txt binds the unchanged tools/check.sh invocation, exact target and OMA_CHECK_GIT_SOURCE=1.
3. exit-code.txt is 0.
4. verdict.json has ok=true, verdict=accepted, errors=[], theorem=OMA.solution and the exact file and imported H3 target.
5. The runner's final nonce and axiom assertions finish successfully. After the last OMA_AUDIT_<32 lowercase hex> marker, the report must name OMA.solution and either list no axioms or a subset of propext, Classical.choice and Quot.sound.

Neither ok alone nor the exit-code file alone suffices: ok originates in lint, and exit-code.txt is written before the final JSON/axiom assertions.
Stock staging/import/candidate limits remain 60/1200/1800 seconds. Guard limits remain 200000 heartbeats and 512 recursion depth.

## What the evidence does and does not retain

The unchanged stock checker authenticates raw Lean JSON message positions: the nonce, guard message and final named axiom report must appear at their expected locations. A trustworthy accepted verdict from that exact checker attests that its positional checks passed.

The published packet does not retain those raw messages. The checker renders them into verdict.log and truncates to its final 6000 characters. Temporary guarded source and stderr are deleted. Full Actions logs cannot recreate the discarded raw JSON. Do not describe the rendered text as an independent replay of positional authentication.

Candidate, staged source, native-object and trace payloads are absent from result/. Their execution-reported hashes are not independently rehashed artifact payloads. Preserve that distinction in the audit.

Read the full job log for compiler archive SHA success, exact nine-source staging, successful no-build/native-manifest transitions, phase=unchanged-stock, and absence of timeout/cancellation/final assertion failure. Record any actual warnings without asserting warning-free compilation from a truncated log.
