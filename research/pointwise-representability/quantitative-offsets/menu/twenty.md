# A fixed-input lower bound of twenty distinct obstructing primes

Session `sess-20261208-2234-4020`. Suppose that $4∤n$ and

    n > 149013464958665414341 = 9^16 + 4·25^14.

If $n$ is a counterexample, ten distinct positive remainders of legal offsets collectively have at least twenty distinct primes congruent to 3 modulo 4 occurring to odd valuation. Every one of these primes is coprime to $n$. This statement gives a necessary condition for a counterexample.

Use the ordered shifts $J=(0,3,4,5,6,7,9,10,12,13)$. An offset at index $j$ is $S_j=α9^{b+j}+β25^d$, where $α,β$ are in {1,4,16,64}, $b≥2$, and $d≥0$. The finite test uses coefficient pairs for which $r-α-β$ is 1, 2, or 5 modulo 8 for the given $r=n\bmod8$. Each positive remainder $R_j=n-S_j$ then has odd part 1 modulo 4, including the case $R_j≡2\bmod8$. If $R_j$ is a nonnorm, the two-square theorem gives an odd valuation at an inert prime. The number of distinct odd-valuation inert primes is even, since their contributions multiply to the odd part modulo 4. Thus there are at least two.

If an inert prime divides two different remainders it divides their difference $α9^{b+i}(9^{j-i}-1)$, where $i<j$. Other than 3, the only possibilities are 7, 11, 19 and 547, by the complete factorization check on the positive differences of J. At 3, all $R_j≡n-β25^d\pmod {27}$ have valuation zero or two by the construction. For the other four primes the chosen candidate has at most one index with divisible remainder. Thus all ten pairs of odd-valuation primes are disjoint. An inert prime dividing $n$ and $R_j$ would divide the norm $S_j$, forcing it to divide both restricted square roots. Those roots have no common odd prime.

## Exact coverage calculation

For every $(n\bmod27,n\bmod7,n\bmod11,n\bmod19,n\bmod547)$, search the listed coefficient pairs and exponents in order of the largest offset $S_{13}$, subject to the preceding finite tests. The largest value ever required for each primitive input class is as follows.

| Input residue modulo 8 | Largest required offset |
| ---: | ---: |
| 1 | 67,090,196,525,228,776 |
| 2 | 29,648,326,927,879,456 |
| 3 | 21,613,627,482,777,639,049 |
| 5 | 67,090,196,525,228,776 |
| 6 | 29,743,690,453,270,081 |
| 7 | 149,013,464,958,665,414,341 |

Each row covers all 21,607,047 residue vectors. In the final row the bound is attained, for example, at vector $(16,5,7,10,66)$. Its first successful maximum is realized by $(α,β,b,d)=(1,4,3,14)$. The table is optimal within this menu and these candidate tests. The search extends to $b,d=64$ with objective ceiling $10^{37}$; each objective beyond either limit already exceeds every entry. The winning coefficients for class 7 exhaust the possible dyadic categories in that class. The computation makes no global optimality assertion over other offset sets.

The Python implementation intersects sets of candidate indices for the four small moduli, then covers the 547 possibilities. The independent C++ implementation constructs each actual integer offset, enumerates the 39,501 small classes via a single integer representative, and takes unions of permitted last residues. It directly confirms each reported maximum. The JSON also provides the three bounds obtainable with odd remainders alone, and an independent check that a single $b$-rotation combined with three $d$-rotations at 547 eliminates every collision among its four repeated exponent classes.

    python3 twenty.py > twenty.json
    g++ -std=c++17 -O3 -Wall -Wextra -Werror twenty-replay.cpp -o /tmp/sun-twenty
    python3 - <<'PYCODE' | /tmp/sun-twenty
    import json
    data = json.load(open("twenty.json"))
    for modulus, tag in [(4, "odd_cases"), (8, "primitive_cases")]:
        for residue, row in data[tag].items():
            print(modulus, residue, row["worst_required_offset"])
    PYCODE

The two independent integer replays are the verification for this finite counting certificate.
