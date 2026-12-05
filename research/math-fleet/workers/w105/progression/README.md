# A 50-bit search for counterexamples to Sun’s restricted four-square conjecture

Every one of the 6,905 integers $n$ in the interval $[2^{49},2^{50})$ satisfying $n\equiv 20{,}979{,}465{,}583 \pmod{81{,}522{,}374{,}472}$ has a representation in Sun’s original form. The largest minimum restricted offset in this family is **390,626**. It occurs at

$$
735{,}108{,}230{,}079{,}607 = 1^2 + 625^2 + 6{,}637{,}225^2 + 26{,}287{,}934^2.
$$

The progression was selected adversarially. Every member is 7 modulo 24. Among the 527 distinct offsets below the upper endpoint compatible with 7 modulo 8, the chosen residue excludes 436 by forcing valuation one at one of 3, 7, 11, 19 and 23. This is the maximum for these five prime-square tests over common residues compatible with 7 modulo 24. For any prime, an exclusion set contained in another can be discarded. The remaining $3\cdot42\cdot30\cdot18\cdot22=1{,}496{,}880$ combinations were searched exhaustively. The five residues modulo the prime squares are 4, 41, 10, 40 and 58, respectively.

The search examines surviving offsets in increasing order at each progression member and stops when it constructs a full representation. The witness table has one row $(n,a,b,c,d,x,y)$ per integer. The verifier reconstructs every right-hand side, checks that the progression has no missing or repeated row, independently finds the optimum via intersections of surviving sets, and excludes every smaller offset at the displayed extremal integer. For that integer, the five-prime sieve handled all but 17 of the smaller admissible offsets. Their additional odd valuations at primes congruent to 3 modulo 4 appear in the JSON certificate.

The verifier uses only the Python standard library. All four coordinates on every witness row are at most the integer square root of $n$. The integer squared terms and their sums fit in 64 bits. Wider bitsets encode sets of offsets. The generator uses SymPy 1.14 for residual factorization and Gaussian norm reconstruction.

```sh
python -I verify.py
python -I search.py
python -I verify.py
```

The SHA-256 of the uncompressed witness stream is `e15a0129b85e028ffdad21d983d913acd8ec16223f6a6d570c3c8113cb65bc09`. Earlier W25 searches checked a 40–200 billion shell-coupling range and 96 selected 60-bit finalists. Both candidate sets are disjoint from this interval. The universal conjecture remains open. [Prior shell search](https://github.com/tharunekam/math-work/blob/3edfc5fa0fd32a3a91737c693cbc435a32b6f35b/research/lefttosolve/OeisA308734.conjecture/obstruction/SHELL_COUPLING.md) · [Prior finalists](https://github.com/tharunekam/math-work/blob/3edfc5fa0fd32a3a91737c693cbc435a32b6f35b/research/lefttosolve/OeisA308734.conjecture/obstruction/targeted-60bit.json)

The branch stores the witnesses as plain text in `witnesses.txt`. The generator writes a gzip copy of the same stream. The verifier accepts either and checks the SHA-256 of the uncompressed bytes.

## Lean proof of the progression theorem

`A308734Progression.every_member_represented` takes only the interval bounds and the congruence as hypotheses. The kernel checks the witness equations in 108 groups. The coverage proof then shows that each eligible integer belongs to one of those groups. The audit expands the conclusion into the six existential quantifiers in Sun’s predicate. It reports `propext` and `Quot.sound`. [Theorem](lean/ProgressionResult.lean) · [Signature audit](lean/ProgressionAudit.lean) · [Checker receipt](lean/lean-receipt.json)

To replay the proof, run this command from the `progression` directory with Lean 4.33.1 on the path.

```sh
python3 -I lean/verify_progression.py --lean lean
```
