# A quantitative tail estimate for the prime-coordinate proof

Use the notation of [the natural-density proof](NaturalPrimeCofactor.md). Write `S` for the permanent Haar survivors, `U` for the full union and `U_J` for its head through the prime cutoff J. Let e_J = μ(U ∖ U_J). There is a direct bound on the Haar mass of the exceptional guard, including its dependence on the chosen finite head.

For a prime p, its conditional probability f_p of a hit is measurable before the p-coordinate is revealed. Let E_p be the event of no hit at smaller primes. Since S is contained in E_p and f_p is nonnegative, the integral of f_p over S is at most its integral over E_p. The latter is exactly the probability of a first hit at p, by independence of the new prime digit from the earlier coordinates. These first-hit events are disjoint.

Sum over p>J. Monotone convergence gives

$$\int_S\sum_{p>J} f_p\,d\mu\le e_J.$$

This argument also covers infinite conditional sums as extended nonnegative functions. Markov's inequality on S, and the trivial bound e_J on the remaining part of the complement of U_J, now give, for every h>0,

$$\mu\bigl(\{\textstyle\sum_{p>J}f_p>h\}\setminus U_J\bigr)\le (1+1/h)e_J.$$

Thus in the subfamily p>d of the sublogarithmic cofactor proof, the upper natural density of the delayed union outside its J-head is at most h+(1+1/h)e_J. Taking h=√e_J gives e_J+2√e_J when e_J>0, and the same bound follows by sending h to zero when e_J=0. The identical computation applies to logarithmic upper density and separately to each fixed color in [the endpoint argument](NaturalCofactorEndpoint.md). Head-dependent cutoff errors still have to be sent to zero at fixed J. No uniform effective numerical rate in the observation cutoff X is asserted.

[Hazard.lean](Hazard.lean) proves the finite survivor accounting and threshold estimate assuming the finite conditional first-hit identities. The passage to Haar measure, the prime-coordinate identities, and the integer sampling estimates above are mathematical arguments. The unrestricted Erdős 25 theorem remains open.

The prior [prime filtration note, equations (1)–(2)](https://erdosproblems.ai/wiki/research/erdos_25/prime_filtration) gives the prime-coordinate conditional hit probabilities and a survivor entropy bound. The ownership convention, stopped cofactor sum and transfer to activated integer counts here use that same conditional-probability viewpoint.
