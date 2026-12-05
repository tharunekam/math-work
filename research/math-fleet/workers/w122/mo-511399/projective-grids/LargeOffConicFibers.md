# Two large off-conic fibers

For $t=10,936$ and $t=47,905$ in the Sadowski coefficient line $(1,12t+7,(t+1)(12t+7)+1)$, the following are every positive integer input. The five smaller exceptional fibers are classified in NineUnrestrictedFibers.md. Together the seven observed off-conic specializations each have exactly four positive inputs.

| $t$ | All positive inputs | Square classes | Pell orbits | Modular residue tests |
|---:|---|---:|---:|---:|
| 10936 | 168, 10936, 43745, 360496235532596602610096 | 8 | 56 | 267784 |
| 47905 | 9961, 47905, 191621, 581320187851966350726792545 | 14 | 208 | 346025 |

Run node large-off-conic-fibers.mjs in this directory to reproduce both rows. The additional modulus $109^2$ removes eight impossible square classes for the first row. The verifier enumerates residue-compatible squarefree multipliers from the coefficient differences, then applies the global finite exponent proof in SingleOrbitExponentBound.md. The largest selected continued-fraction period is 2704298.

The balanced Pell enumerator multiplies consecutive continued-fraction matrices in blocks of 64. Completed equal-sized blocks are merged in chronological order. The first column of their exact product is the ordinary convergent. It determines the smallest norm-one unit at the first even-length convergent whose next complete denominator is one, and checks the norm directly.

For a generalized Pell stream the same matrices recover each convergent for which the signed next denominator is one. The norm and representative interval $0<H<kP$ are checked exactly. After the first two partial quotients the denominators are positive and increasing. For a subsequent block with upper-left matrix entry $A$, the new denominator is at least $A$ times the preceding denominator. Summing $\lfloor\log_2 A\rfloor$ over disjoint blocks therefore gives a rigorous binary lower bound on the denominator. Once that bound exceeds the binary length of $kP$, every later denominator is too large for a representative, because the associated positive radical coefficient is at least that denominator. This permits a stopping test without updating multi-million-bit convergents at each step.
