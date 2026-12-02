# A302920 private kernel result and canonical candidate

Pinned Lean 4.33.1 accepted the complete literal disproof and the stronger theorem that arbitrarily large prime squares lack the specified representation. The run exited zero in 376.336 seconds on Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. An independent comparison of the raw inputs, run record and compiler log gave the following SHA-256 values.

| Item | Bytes | SHA-256 |
| --- | ---: | --- |
| Registered statement | 942 | `128aa25d98edbd3915d73e97d9f1c13aa9f7f27c8ca3c0c9ff5bc61702494229` |
| Frozen canonical candidate | 524,250 | `99a5085118bc3e229d6dca3e2f1c99dbcbfa5ac06aba5e91050ac953cb53b16f` |
| Checked literal file | 530,650 | `8bfc0e6d3eacae3db804a6095a3b7a54b99469bb10e8b30c0c753ecc4c9cdfb3` |
| Raw compiler log | 33,151 | `c27c52dce57b6b44fd9b0e8d06229819de765e33ee0eee8caf4724161d6bd72f` |
| Raw run record | 2,866 | `3e4f89ac91dc1bb6ed5efd360f1caa4d477d4bdcfa2342b2b2a0c6ad664fd3ae` |

The registered proposition quantifies over every natural prime and asks for nonnegative integers satisfying $x^2+2y^2+3\cdot2^z=p^2$. The checked final declaration negates the **exact UTF-8 text** of that proposition. A second comparison, ignoring whitespace, verified the separate literal guard. The stronger declaration and its guard quantify over every natural bound and produce a larger exceptional prime. Both endpoints are unconditional. The file supplies its internally proved uniform least-prime bound to the conditional arithmetic result.

The 52-byte canonical import header became a 5,950-byte audit header using Lean's module system, 117 named Mathlib imports and exposed public definitions. The next **524,070 bytes** are identical, including the complete infinitude theorem and all supporting declarations. Their common SHA-256 is `d4c69435e48f35410017dc094754adc005f3f356b646afebf8167c878076b30f`. At the final declaration, the canonical theorem name and type reference became a private audit name and the literal negated proposition. Its 64-byte proof expression including surrounding whitespace is identical. The audit adds 434 bytes containing two independent type guards and their two axiom-report requests.

The raw log contains exactly two axiom reports. Both `A302920PrivateLiteral.disproof` and `A302920Full.infinitely_many_exceptional_primes` report precisely `propext`, `Classical.choice` and `Quot.sound`. The log contains 122 warning diagnostics and zero error diagnostics. The run record reports no guard-triggered stop and a machine-wide OOM counter of 252 both before and after the run.

The canonical statement has Git blob `685f8f8012e3f9b55f2d3a9107300d225013c768`. The frozen canonical candidate passed the submission linter. An official acceptance verdict still requires the unmodified checker to build the registered module, elaborate the exact canonical file using its legacy Mathlib imports and named target reference, append its own guard and complete its own axiom audit. The prior official attempt on the predecessor terminated during prerequisite compilation before reaching the submission.
