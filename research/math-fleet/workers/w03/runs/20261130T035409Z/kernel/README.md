# Actual native evidence for A086811 integrality

All project writes and verification requests target `tharunekam/open-math-agents`. Public pinned compilation dependencies are build inputs only.

## Accepted w03 layers

| Layer | Selected new declarations | Actual run | Source commit |
| --- | ---: | --- | --- |
| Weighted divisor parity | 2 | 46352524179 | 2f6caf1cedb2354f3fe5e8d928e6814dfdf1cc1f |
| Missing odd prime | 3 | 46354332939 | d06251525cb5d593b7674485f152f2745f2ec46b |
| Partition contribution parity | 3 | 46356228050 | b8c823f7dd65c71dedaedf9b90aa5f4abb2044c9 |
| Finite coefficient parity and cyclotomic units | 9 | 46359815106 | f2186a9f4f06462b26ed42fde9238d51ec8f5e8d |
| Exact coefficients and general prime-cover integrality | 9 | 46363401032 | d9103ed09e840b236eb2a711eb3f76a130ea5e91 |

The total is 26 selected helper declarations, each with a literal exact-type guard. This is not a count of catalogue solutions or globally novel theorems. Embedded earlier source bodies are proof dependencies and are not counted again.

The fifth request is `1c30c7d045709000000cd5a5652c84b9d659c3a1`. Its artifact `15350749139` has ZIP SHA256 `4ac73dfb8b7dca6034f35075c0412241554c295bec1bbcabdd2def217d745c4f`. The real compiler exited zero, and all 18 source/guard reports contain only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` is accepted. The verification key is `0deb145c3150a19e5aef4322951ee64d88e39ebc16dbd88bf6f03fc0244c6566`.

The runtime verifies Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, the complete nine-dependency manifest, exact input bytes, and fixed literal guards before accepting. The complete actual fifth archive, including its checksum file, is preserved under `general-integrality/attempt-2/`; its independent receipt review is stored alongside it under `independent-review/`.

## Adopted owner all-index endpoint

The distinct w07 source `154cc07acfd97da6c42f3e215ccd9e7ce88f49b7` completes the exact all-index integrality statement for `n >= 2` and prime `q > n`. Its actual run is `46362039687`, job `141659157006`, artifact `15351011595`, ZIP SHA256 `96c187bdee6e07a2f4124d62f91e10947045cb02be9b8b49ef8aaddf68536276`.

All 28 source modules plus the final audit exited zero. Every one of the 198 audited declarations has only the three allowed axioms. These audit entries include definitions and reused helpers and are not 198 new theorem claims. The final verification-manifest SHA256 is `861098bcd0aae5490fafa42b93953b57bebb37c2cd7205c2ff280773c38b7635`.

Independent reviewers bound all 33 artifact members, source sizes and hashes, source Git blobs, manifest, runner, workflow, and reconstructed axiom-audit text. The endpoint and literal guard were separately read for mathematical scope. These reviews passed. Actual logs are under `owner-all-index/46362039687/`, and pinned source snapshots and reviews are under `../integrality/owner-adoption-review/`.

## Preserved failures and trust boundary

The original weighted-divisor attempt failed one quotient rewrite. The first missing-prime attempt failed two nonnegativity side goals. The first finite-product/unit attempt failed pinned-API and coercion elaboration. The first general-integrality attempt failed three local elaboration steps and remains under `general-integrality/attempt-1/`; its three reviewed repairs passed on the second attempt without adding a mathematical hypothesis or changing the literal guard. Failed logs never count as accepted proof evidence.

The native runs reused pinned prebuilt dependencies. This continuation verifies the stated pins, inputs, actual checks and axiom reports; it does not claim to have rebuilt or independently attested the origin of those dependency binaries.

The all-index integrality conjunct is certified by the owner endpoint. All-index nonnegativity and the complete catalogue conjunction remain unresolved. The ordinary sign-research packets are separate mathematical results, not native Lean receipts. No official catalogue checker is represented as run.
