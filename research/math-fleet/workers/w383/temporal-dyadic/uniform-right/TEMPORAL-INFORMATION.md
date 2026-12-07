# Information in the temporal word when the eastern half is unrestricted

For **every** length-N center word, the number of strictly western N-bit initial prefixes that can produce it under some eastern completion is at most
```
2 · (10000001/572152) · (1276943/1000000)^N.
```
All six-cell controlled eastern boundaries from [UNIFORM-RIGHT.md](UNIFORM-RIGHT.md) are included. The estimate is independent of the desired temporal word. An individual western prefix of high descriptive complexity therefore forces high complexity of its center trace under every eastern completion.

For a prescribed center color, the next letter is either the unique C (black) or one of A,B (white). The same 4,594-state automaton as before has a different positive integral vector V. With absent successors assigned value zero, every state satisfies
```
1000000 · max(V_A+V_B, V_C) ≤ 1276943 · V_current.
```
The smallest integer slack is 1,479,582; min V=572,152 and V_start=10,000,001. Induct on the *specified* remaining center word. The count of compatible effective strings is at most (V_current/min V) times the indicated power. Each effective string gives at most two possible western prefixes, by supplying the final center bit and reconstructing the west. This proves the bound without an assumption of stationarity or independence.

Let K denote prefix-free Kolmogorov complexity. Since the finite upper language can be generated from a center word, a western prefix can be described by a self-delimiting program for the word followed by its index in the computed finite list of western prefixes. The number of additional index bits is determined by N and the fixed rational bound. Thus uniformly over every genuine orbit,
```
K(center[0,N)) ≥ K(western initial N bits) − N log₂(1.276943) − O(1).
```
In particular, for almost every fair western initial half, every eastern completion satisfies liminf K(center[0,N))/N ≥ 1−log₂(1.276943) > 0.6473. Alternatively no complexity theorem is required for the probabilistic assertion: at most 2^(hN+1) different words admit a program of ≤hN bits. Multiply by the finite fiber bound above and divide by 2^N. For h<1−log₂(1.276943) the probabilities are summable, uniformly over all eastern choices.

There is also a metric formulation which allows an arbitrary fixed reference trace, including a noncomputable one. For any prescribed binary trace, at most 2^(NH₂(δ)) center words are within δN changes of its length-N prefix when 0<δ≤1/2. Here H₂ is binary entropy. The same argument excludes eventual or subsequential tracking that closely whenever H₂(δ)<1−log₂(1.276943), for almost every western initial half and every eastern completion. In particular δ=4/25 works by the exact integer comparison
```
1276943^25 · 25^25 < 2000000^25 · 4^4 · 21^21.
```
One can impose a countable list of reference traces simultaneously. Replacing the Hamming ball by center words with at most δN temporal flips gives at most twice as many candidate words. Thus for almost every western half all eastern completions have temporal flip density bounded away from both extremes, with lower limit at least 4/25 and upper limit at most 21/25. The limiting entropy threshold corresponds to δ≈0.16549976. These conclusions do not infer complexity or positive frequency from the all-white initial negative half.

The sponsor's [equivalents catalog](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/equivalents/CATALOG.md) credits the adjacent-column reconstruction and an upper bound on spacetime pair-word growth. Here the counting fixes the entire center word first and estimates its possible western input prefixes under arbitrary eastern control. Run `node check-temporal-information.mjs` to replay all 4,594 signed integer inequalities and the finite Hamming comparison.
