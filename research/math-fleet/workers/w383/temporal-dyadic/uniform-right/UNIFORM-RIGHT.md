# Center frequency bounds uniform over every right completion

For almost every sequence of independent fair bits on the strictly negative initial sites, there is a single N₀ such that **every choice of center and right initial half** has between 259N/1000 and 713N/1000 black center observations in the first N ticks for every N≥N₀. The inequalities are strict. The right-hand choice may depend on the entire left sequence. The statement also holds if an adversary supplies a new unrestricted bit beyond site 6 at each time, with the Rule 30 equations enforced on all sites through site 6.

This ordering of the quantifiers is important. The sponsor's [RandomConfigurations.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f978db53af2857705061b9e08fad91203bb/equivalents/Rule30Equivalents/RandomConfigurations.lean) proves the sharper density one half for almost every random left side after fixing one right side. Its trace bijection also gives distributional independence for a random right half. The proof here bounds the number of left sides for which *some* right choice produces a biased prefix, allowing an uncountable set of right sides simultaneously. David Condrey classifies the completely constant traces in [arXiv:2609.09431](https://arxiv.org/abs/2609.09431). This result does not determine the frequency from an all-white negative half, as in the singleton prize problem.

## Recovering the west

At each time write b for the center bit and e for its eastern neighbor. Encode a white center as A if e=0 and B if e=1. Encode a black center as C regardless of e. These three symbols determine b and b OR e. An effective word of length N, together with b(N), recovers the initial bits at −1,…,−N. The first western history is b(t+1) XOR (b(t) OR e(t)). If w_j denotes the history at site −j, continue using
```
w_(j+1)(t) = w_j(t+1) XOR (w_j(t) OR w_(j−1)(t)).
```
At stage j the history is known through age N−j. Each word therefore encodes at most two N-bit left prefixes, including both possible last center bits.

For comparison, BA and BCB are forbidden. B forces e=1 at the next time, and a following black center then forces e=0 one step later. Avoiding only these patterns yields the three-state weighted transfer matrix with rows (1+t,1,0), (0,1,t), (1+t,0,0), where t weights a C. Its dominant root satisfies λ(λ−1)(λ−1−t)=t(1+t). Keeping the six actual eastern cells yields the stronger rational constants above.

## Six eastern cells and two positive integer certificates

An eastern configuration is a 6-bit word, with its low bit at site one. The start set contains all 64 configurations. For an effective symbol, retain only the configurations with compatible low bit when the center is white. Advance each accepted configuration under Rule 30 with the specified center as its western neighbor and either possible new bit as its eastern neighbor at site seven. Union the resulting configurations. A nonempty set is a state; the procedure yields exactly 4,594 reachable states. Each state has at most one successor per effective letter. All actual words remain in this finite language.

Assign weight a to black letter C and weight b to each white letter. A positive integer v_s for each subset state gives a finite bound if, for every state s,
```
Q [ b(v_A+v_B) + a v_C ] ≤ M v_s,
```
where missing successors have weight zero. The attached certificate contains the two vectors. All 9,188 inequalities are checked with integer arithmetic. By induction the sum of the weights of the length-N words from the initial state is at most (v_start / min v)(M/Q)^N. There is no approximation of an eigenvalue in this bound.

| Tail | a | b | M | Q | Threshold p/q | Least integer slack |
|---|---:|---:|---:|---:|---:|---:|
| Low black count | 3 | 10 | 146406 | 10000 | 259/1000 | 1773470 |
| High black count | 7 | 2 | 97665 | 10000 | 713/1000 | 12263445 |

For either row the exact inequality M^q < (2Q)^q a^p b^(q−p) holds. The quotients of the left side by the right side are at most 0.900481253 and 0.573386486 respectively. A word in the indicated tail has weight at least (a^(p/q)b^(1−p/q))^N, by the direction of the tilt. The count of exceptional western prefixes divided by 2^N is at most
```
2 (v_start / min v) [ M / (2Q a^(p/q)b^(1−p/q)) ]^N.
```
Both tails are summable. Borel–Cantelli gives the stated simultaneous conclusion; independence across horizons is unnecessary. For every integer spatial site the same result holds at once: translation by a fixed finite distance preserves a product-fair infinite left tail, and allowing any finite change at its near end preserves a null exceptional set.

The same counting bounds apply to deterministic west prefixes of sufficiently large prefix-free Kolmogorov complexity. The exceptional words can be listed from the finite graph and the final center bit, with O(log N) additional bits for the horizon. The singleton's negative half is completely specified by N and fails this complexity condition.

Run `node check-uniform-right.mjs` to rebuild all reachable states, check all integer certificates, and compare the language and west reconstruction with every full-cone input of lengths 1,…,9. Those independent direct evolutions cover 699,048 initial windows and observe 4,119 distinct effective words at length nine. The two larger block-count checks at lengths 256 and 512 in the archived numerical record provide a second evaluation of the same six-column transfer. The inequalities above have been verified by the standalone integer program. A native Lean certificate is a separate step.
