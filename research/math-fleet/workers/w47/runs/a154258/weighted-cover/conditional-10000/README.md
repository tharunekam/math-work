# Conditional sparse-prime extension through 10000

This is a modular obstruction result, not a proof of the root. It extends the existing finite exclusions to additional, noncontiguous prime supports without redoing their core searches. The base assumptions are the previously recorded both-parity exclusion through 2200 (source d122b2bb874e9064075af8575ffa347ed5ff5d5c) and the odd-only exclusion through 3000 (pair-orbit/weighted-3000/odd-reservoir.log). Neither base core was independently replayed in this calculation.

## Extension lemma and exact replay

For each odd prime p, compute a full Fibonacci state period T and a period S of its squared coordinate. To restore a group G of covering primes, fix a surviving pair (s,t) for all outside primes and fix s,t modulo 6. Vary s and t independently by multiples of L_T and L_S, the respective lcms of the outside periods and 6. The admissibility conditions (including parity) and all outside residuals are unchanged.

For p in G, write g=gcd(T,L_T) and h=gcd(S,L_S). Under uniform independent choices of the two lift parameters over their common finite periods, the Fibonacci coordinate is uniform on its g-coset of positions modulo T; the squared coordinate is independently uniform on its h-coset modulo S. Let A be the largest fraction of any g-coset with any given Fibonacci value modulo p, and B the analogous fraction for the squared-coordinate h-cosets. Conditional on either coordinate, a forbidden target sum has probability at most the other coordinate's maximum fraction; hence its probability is at most min(A,B). A union bound strictly below 1 for G guarantees a lift that avoids every forbidden target in G. Reverse the recorded group deletion sequence to restore all removed primes. Arbitrarily large nonnegative lifts are possible by adding full joint periods, so index lower bounds cause no problem.

Even if some leftover primes or some of the removed primes do not divide a proposed progression step, the recorded bounds are valid: use arbitrary residues for absent primes and ignore their extra avoidance constraints. The base exclusion is sufficient to seed the reverse lift for all base primes, with the leftover primes OMITTED from the proposed support. Using their periods in the lifting lcms is harmless; adding a stride constraint never invalidates the stated bounds.

The program computes rational weights by exact integer modular enumeration, and its verifier independently reconstructs every maximum by a position/value histogram (rather than the generator's sliced Counter). It checks every group bound strictly below one, every period replay, and the final residual support. The largest group bound in either 10000 calculation was 2/3. A failed-to-remove prime is not a covering prime or a counterexample; it is merely outside this sufficient exclusion family.

Commands:
```sh
python3 extend.py --limit 10000 --core 2200 --out certificate-10000.json
python3 extend.py --out certificate-10000.json --verify
python3 extend.py --limit 10000 --core 3000 --out certificate-10000-odd-core3000.json
python3 extend.py --out certificate-10000-odd-core3000.json --verify
```

| Assumed base | Base odd primes | New primes removed | Groups | Remaining new primes | Total excluded support size |
|---|---:|---:|---:|---:|---:|
| Both parities, 2200 | 326 | 286 | 210 | 616 | 612 |
| Odd inputs, 3000 | 429 | 238 | 185 | 561 | 667 |

In particular any proposed unsupported class whose odd prime divisors are contained in the applicable base plus its removed-prime list is ruled out. Both lists include 9973. These are not contiguous bounds through 10000. No claim about an isolated input or full root verification follows.

Local generator plus independent replay succeeded on both 10000 datasets; exact expected SHA-256 of generated JSON (no trailing newline):
- certificate-10000.json: 02ab7daafe2f889ef1c1f7b7e6c69cac8130fa0f2dc5a87de08a39716efc7900
- certificate-10000-odd-core3000.json: a16b377b83d65b471f8333d8be3bac090df6004fcca9de1787156bef2ff3176b

Locally tested source SHA-256: 0852c74b7627f08c871c205fe6f94da078564dda41bd770c01f093a35a2b73b2 (git blob 061e35700c971de3b9ce9ad2229664f32648e717).

## Unbounded analytic escape criterion

A useful general specialization: for any already supported residue class with a finite prime base, fix a witness t and a surviving s0. Let L be an even common multiple of the base Fibonacci state periods and 3. For an additional p not dividing 10, write r=T_p/gcd(T_p,L). In a splitting field of X²-X-1 over F_p, its two distinct nonzero roots alpha,beta satisfy alpha beta=-1. Since L is even, beta^L=alpha^(-L). The state recurrence is diagonalizable, so r is exactly the order of alpha^L: the initial Fibonacci state has nonzero components in both eigenspaces. The condition F_(s0+Lx)=c is a quadratic equation in alpha^(Lx), with nonzero leading coefficient, hence has at most two solutions modulo r. Thus any finite extra prime set E with sum_{p in E} 2/r_p < 1 can be escaped simultaneously, for arbitrary prescribed target residues. In particular if |E|=k>0 and every extra prime p does not divide F_(L*lcm(1,...,2k)), then r_p>2k, since r_p<=2k would force T_p to divide that Fibonacci index. The union bound applies. This proves an explicit sufficient criterion for arbitrarily large prime factors, with no asserted pointwise prime residual. This argument is mathematical only; it is not a new Lean kernel theorem.

## Follow-up using the later both-parity 2300 core

The later W47 checkpoint establishes the contiguous core through 2300 (341 odd primes). Replaying the same exact method with `python3 extend.py --limit 10000 --core 2300 --out certificate-10000-core2300.json` removed 282 of 887 new primes in 208 groups, leaving 605 new primes. The maximum group bound was 2/3 and the largest removed prime 9973. The resulting both-parity excluded noncontiguous support has 623 primes. The independent replay passed; expected generated JSON SHA-256 is `38faf609fa83d4bb6c0c8eb941f04507851a606780271e6377404562a3b2ccae`. This adopts the latest core result without claiming an independent replay of that core.
