# Common square at input one

For `8 ≤ r < s < t ≤ 768`, set the three coefficients to `r²−1`, `s²−1`, and `t²−1`. Every one of the 73,162,540 triples has a square product at input 1. The complete census through input 32,768 found exactly 1,870 triples with a second input. The remaining 73,160,670 had a single input. Every recorded witness was independently checked by integer square root.

For each input `x`, write `K(r)` for the squarefree kernel of `1+(r²−1)x`. The criterion for the triple is `K(t)=(K(r)/g)(K(s)/g)` with `g=gcd(K(r),K(s))`. If an odd-exponent prime `p` divides `K(r)`, exactly one partner kernel must contain it. Subtracting the two weighted linear values shows their difference in coefficients is divisible by `p`. Thus the partner index is congruent to `r` or `−r` modulo `p`. If the first kernel is 1 the program looks up equal partner kernels. This covers every unordered triple once. The sieve enumerates complete prime factorizations along each residue progression and then independently reconstructs the exact integer kernel.

`AnchorIdentity.lean` checks the divisor implication over the integers under Lean 4.33.1. Its axiom list is `propext, Quot.sound`. `small.txt` reports the smaller census of all triples from 2 through 24 through input 128. `Audit.py` multiplies the cubic directly at every point of that smaller box, recovering the program's full list and multiplicities. It also replays every point in `anchor-768.txt`.

The bounded census leaves large inputs and coefficients outside this family open. No complete root witness was found in this range.
