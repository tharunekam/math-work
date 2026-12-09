# Independent source-bound receipt — sess-20261209-0757-watch-a71c

Original [run 48174575003](https://github.com/tharunekam/math-work/actions/runs/48174575003/job/147861070856), research commit d89c88293442861643dd73e0763c77d04f644789. Canonical e60c9d82eabedc3729259f45cccb2a38a0ab94a3; formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; Lean 4.33.1 Windows; stock tools/check.sh blob 811104a5e4640936c6756b6af84cebb84c13f9bc. Downloaded all five archives, independently recomputed SHA256 and matched the GitHub artifact digests; recomputed each submitted source SHA256 and Git blob and matched bindings.json. Read each verdict.json, check.exit and parent-build.json. All four parent stage/build exits were 0. The environment archive 16230679314 SHA256 22a6d356fa18d1216778d7cdc18d160ecc8fef05affbafd60adcba4c4e2a1745 binds the shared tools and pins.

| Case | Archive ID | SHA256 of archive | Source SHA256 | Git blob | Parent blob | Stock verdict / exit |
|---|---|---|---|---|---|---|
| r11-1 | 16233074565 | 4ed611d202cc37cab96c985e8927e4cd3c832ea4a5a7258e0578e3b5ebea5f0d | 032c664f3984c9ec1807a4352dc16ed2bf1d384294cf27c6f96de16130ebb44f | 0dbde01cee5c0fbe5b91b200b453ea93853562ed | a96522282ac0caea0b90ff46dd0c2f50345b9e8c | accepted / 0 |
| r11-2 | 16234831892 | c771c9c98bd87b361940b9860175ac549dc94677a9cd81828f058dcbf9e5c71e | 532e961068589160883ef86ec0c714f217a1bd70dc5ec7ec6f3eb694eb64f85d | 73b68f21bd8eb4f477c8ed93b249e8e2eaf79f7a | ef960eac7f6797bd8e6a0d5d326bc1f360cf9a25 | accepted / 0 |
| r11-3 | 16235700707 | cd3d427b4071b9521139286c71b54183ef7c3568d53b78e8222d05523a774edb | b219488cc6ff49ed8d50f775633a238c1e2c55e3a8281e80ff45e9c360c37d89 | 0ab3d763ad2c28bdb4fa826c0cd9b5d024736587 | 2ccfa1999f441ab848a9ab00012bbec785631c64 | accepted / 0 |
| h1 | 16233147081 | 1cdeea15cadd47f26da1d44dbc6fb9c5091a76a72f844d3634227bf19a593778 | dacc029911815539c9b90902f82c63c11854f569ec1dca619f3489ba5859c799 | e3a0d50825b8735fcca892ef0c113c6101cb759c | 8c0262b39c929c656f937c54e255ff106da63e8b | rejected / 1 |

Exact checker typed target names (all OMA.solution):

- r11-1: OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H1_R1_H2_R1.H1
- r11-2: OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1_H1_R1.H1
- r11-3: OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1.H1
- h1: OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1

Three accepted verdicts report only propext, Classical.choice, Quot.sound; credit original sess-20261208-0624-a091. h1 first actual error OMASubmission_480.lean:1025:20 Application type mismatch in OutsideData.mk ord hcore E (filtered primeFactors product versus P n); subsequent heartbeat timeouts, false decide at 1101:2, failed rewrite at 1125:8, unknown constant Force8191Supply.supply at 1155:8. Rejected historical source, not a dependency fault or mathematical counterexample. Do not count its failed axiom output. Corrected source separately accepted in run 48200305969 and filed #231900; three accepted r11 leaves filed #231779. No repair claim or new submission needed. Corrected Ubuntu run 48170843549 remains queued; the existing clean acceptance supersedes it for publication. All three currently filed PRs #231779, #231900, #231945 remain open, their five paths returned 404 on canonical main. This is receipt-only work; no ownership changes or new mathematical claims.