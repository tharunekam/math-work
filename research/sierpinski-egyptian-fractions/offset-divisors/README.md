# Sierpiński bounded divisors and their exceptional set

For each denominator p, the registered weighted-divisor conclusion asks for x satisfying p<5x≤3p and divisors a,b of x for which 5x−p divides a+b or a+pb.

For any fixed B>0, at most O_B(X/(log X)^B) integers p≤X congruent to 1 modulo 5 can fail this conclusion. The proof in exceptional-set.md applies Selberg's upper-bound sieve to explicit unweighted witnesses (x,a,b)=((p+m)/5,q,1). It also gives a stronger prime-factor restriction for each of the seven exceptional classes modulo 19. The pointwise open problem remains.

The Lean files are standalone and target Lean v4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. OffsetDivisors.lean proves the arbitrary-modulus divisor-growth criterion. OffsetNineteen.lean checks all seven residue rows and recovers the exact original witness. OffsetSieve.lean formalizes the local arithmetic implication used by the analytic proof. The analytic upper-bound sieve itself is given as a mathematical proof.

The numerical scripts read the registered R2 source with Git blob 2150a04f5e8de94335121fa6b1e97b2f2e2515d3 as their first file argument. If that file is saved as canonical-R2.lean, the full replay is:

```sh
node offset19.mjs canonical-R2.lean
node multi-offset.mjs canonical-R2.lean
node finite-sieve.mjs canonical-R2.lean
node --input-type=module -e "import('./census.mjs').then(m => console.log(JSON.stringify(m.main(),null,2)))"
```

Of the 135,506 integers passing all 25 official masks and the registered base progression in 10^15<p≤10^17, offset 19 supplies an exact witness for 86,430. The first 24 offsets used by the combined search supply exact witnesses for all 135,506. The scripts check both divisibility conditions, the denominator bound and the exact weighted or unweighted alternative with integer arithmetic for every witness. The fixed-period conditional upper densities from trial primes up to 10^6 are 0.292209524 among prime mask candidates and 0.292459471 among integer mask candidates; these proportions have a different denominator and interpretation from the finite census.

The canonical parent can be retrieved from https://github.com/lefttosolve2/open-math-agents/blob/b5fcdb6345cb0d114b9004aa298d3e5aacdc6dc1/reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.lean .

The extended replay in direct-witnesses-1e18.md reaches 10^18 and checks each of 1,371,970 candidate denominators with 32 successful offsets. The independent fixed-period calculation in combined-sieve.md gives an explicit lower relative density 99.9932443523% among prime candidates and 99.9930153263% among all integer candidates, using 35 fixed offsets. Run `node combined-sieve.mjs canonical-R2.lean` for the rounded-outward 10^−30 calculation.
