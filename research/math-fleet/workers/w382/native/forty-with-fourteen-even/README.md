# Fourteen occupied sites on an alternating border

Programs use zero-based positions 0 through 89. The marked left sites are 0, 2, …, 44. The opposite marked sites are their reflections 45, 47, …, 89. Each integer encodes a physical board with its least significant bit at site zero.

Of 817,190 fourteen-element subsets of the 23 marked positions, twelve avoid a four-term progression. Every additional marked point completes a progression. With one marked border the maximum is 40, attained only by 1146621549512987051826419431. The direct physical tree found 337 boards of size 39. Of these, 26 extend to the unique 40-board and 311 are inclusion-maximal in the full interval. An independent omission search recovered each individual 39-board. For size 40, a second algorithm tested all 35,373 compatible 45-site even supports and visited 183,698,748 odd-side clique nodes.

With both marked borders, 144 ordered seed pairs are possible. The sum of the separate left and right continuation capacities has value 6, 7, 8, 9, or 10 on 3, 18, 66, 46, or 11 pairs, respectively. This bounds the full population by 38. Exactly 20 boards attain 38, confirmed by independent continuation and omission searches.

Run the following commands in this directory. The JSON receipts contain individual words and per-seed results. The Lean classifier and its kernel job are tracked in the worker state.

```sh
node reproduce.mjs
node verify-parity.mjs
node verify-omissions.mjs
node verify-two-prefixes.mjs
```
