# Sun's Fibonacci–prime representations on the next ten million inputs

Every integer in the closed interval [30,000,001, 40,000,000] has an odd prime representation with Fibonacci shift at most 142,273. The shift has the original form F_s + F_t², with s,t greater than one and at least one Fibonacci summand odd. The threshold is attained at exactly one input, 39,352,194. Its witness uses F₁₂ = 144 and F₁₄ = 377, giving 144 + 377² = 142,273 and residual prime 39,209,921.

The file `sharp-histogram.json` records the exact number of inputs and first input for each of the 227 attained minima. Generate it with `node measure.cjs`. The per-input search enumerates every admissible shift up to 196,443 in increasing order and tests its residual against a complete odd-prime sieve. Every input was covered. A shift beyond the cap cannot decrease an attained minimum. The independent Python replay `python verify_histogram.py` shifts packed prime masks over each interval and recomputes every histogram count and first input.

Combining this computation with the original kernel-verified prefix [5, 30,000,000] gives the same exact uniform threshold of 196,443 on [5, 40,000,000]. The previously verified witness at 17,582,216 still forces that threshold. The extension result recorded here is computational. Its Lean checker receipts are tracked separately. The unrestricted conjecture remains open.
