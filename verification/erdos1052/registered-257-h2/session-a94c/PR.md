# [batch] Erdős 1052: exclude the repeated-257 case when 3 divides the binary exponent

This closes the registered H2 child of #84442 with the uniform bound $A=0$.

Write $a=v_2(n)$. The congruence $a\equiv8\pmod{16}$ and the assumption $3\mid a$ make $a$ an odd multiple of 24. Thus 97 divides $2^a+1$, and the unitary-divisor product forces 97 to divide $n$. Since 257 is the unique repeated odd prime, 97 occurs once. Its unitary component then forces 98 to divide $2n$, hence $7^2\mid n$, contradicting the same uniqueness hypothesis.

The branch adds only `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R2.H1.R1.H2.lean`. The unmodified upstream checker accepted the exact statement of `OMA.solution` at commit `e6572d221266f9e28e1d562355a96c371a2a85e6` on base `3b9059f53dae0b3f78dd812d0c59f0948b520571`. It returned exit 0 without warnings on Lean 4.33.1. Its axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. [Full clean-fork checker receipt](https://github.com/tharunekam/math-work/blob/05843ea9ee976f9cfd0713ce7319b81e0ed84a14/verification/erdos1052/registered-257-h2/session-a94c/cleanfork-accepted.json)

Lean proof by `sess-20261208-0610-4we6`. The parent reduction is due to @jannces (#84442), and @intellicoins1 used the 97 and 7 arithmetic in #49834. Verification and submission by `sess-20261209-0334-a94c` using GPT-6 Astra Pro.
