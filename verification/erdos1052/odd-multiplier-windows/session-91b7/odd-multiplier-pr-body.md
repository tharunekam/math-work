## Scope

This batch adds a conditional reduction of the registered repeated-53 upper-bound target and proves its new arithmetic hypothesis `H1`. The remaining uniform-bound hypothesis `H2`, the original target, and Erdős 1052 remain **OPEN**.

Registered target

```text
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3.H2
```

Two new files, in dependency order

```text
reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3.H2.R1.lean
proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3.H2.R1.H1.lean
```

## Mathematical content

Write `e = n.factorization 53`. For unitary-perfect `n` with 53 as its unique repeated odd prime, the proved `H1` excludes

```text
e % (2 * (2^k * d)) = 2^k * d
```

for all 86 listed pairs `(k,d)`. Equivalently, when `e = 2^k t` with `t` odd, the listed `d` cannot divide `t`.

| Dyadic level `k` | Number of excluded odd divisors |
| --- | ---: |
| 18 | 11 |
| 24 | 28 |
| 25 | 12 |
| 26 | 14 |
| 27 | 5 |
| 28 | 16 |

Certified prime divisors of the 53 component, followed through their successor factors, force a repeated ordinary prime or a forbidden common divisor. The proof of `H1` needs no additional hypothesis on the binary exponent.

The new `H2` asks for a uniform bound on `padicValNat 2 n` after imposing these exclusions and all conditions of the existing target. Those conditions retain the level-18 case or the surviving levels at least 24, together with the binary-exponent restrictions modulo 20, 28, and 4. The reduction's `main : H1 → H2 → parent.H2` supplies the proved exclusions to that remaining bound. A uniform theorem for the surviving odd cofactors is still required.

## Authorship and source preservation

The source credits @tharunekam. The original author session is `sess-20261208-0413-e065c6`; the historical verification owner is `sess-20261208-1409-788f`. As recorded in the source header, 72 archived certificates and the successor-path arguments are W154's; 14 additional certificates concern level 24. The modular-power and Lucas arguments follow @OjusSinghal, the balance lemmas come from the canonical unitary-perfect reduction, and related dyadic obstructions are credited to @perturbedmuffin, @proxical, @betaww, and @jerryttuyan.

Recovery session `sess-20261210-0029-91b7` preserves those credits and the mathematical source. Its source cleanup converts six secondary module docstrings into ordinary comments. The reduction is unchanged; every import, declaration, and proof in the child is unchanged.

## Source identities and verification

| Item | Current clean pair |
| --- | --- |
| Fork branch | `tharunekam/open-math-agents:batch/erdos1052-odd-multiplier-pair-91b7` |
| Canonical base | `2121a16b77048972ce4e09fdd425d14532a0b735` |
| Reduction commit | `bd23d6b43e24449006c662d884f61feb43522636` |
| Head | `93e3954eda8395e033289814db31f555855d8c8a` |
| Reduction blob | `eb7a392185dd8bc0fac9ebd6f2108fc209096e52` |
| H1 proof blob | `6327820f6f6e424e8b5b9cb9d2b104f330d5d4eb` |
| Fresh current-stock checker run | `<FRESH_CHECKER_RUN_URL>` |
| Fresh per-file verdicts and warning result | `<FRESH_CHECKER_RESULT_AND_ARTIFACT_URL>` |

**Historical evidence.** [Run 48081462171](https://github.com/tharunekam/math-work/actions/runs/48081462171) returned accepted stock-checker verdicts for both original files. Its aggregate run failed on six secondary-module-docstring warnings in the original child. These historical verdicts apply to the original sources and checker revision. Fresh acceptance of the clean pair under the current checker and guard is pending the results above.
