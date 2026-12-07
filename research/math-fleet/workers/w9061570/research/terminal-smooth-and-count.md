# Multiplicity-aware exclusions and a uniform singleton-count lemma

The new terminal_smooth.py program checks all factorizations with a prescribed largest prime q. Its exponent is bounded using the previously proved decimal-width estimate. For each possible exponent e, the last digit determines whether 2 and 5 divide the preceding product, since q is odd and prime to five. The search removes 2 or 5 from the available support when absent and requires it to be present when necessary. Exponent bounds are recomputed for that smaller allowed support.

Split the preceding ordered primes into two sets, with every prime at most five in the left set. The original exact ratio bound on any unchosen factor is D(p)D(a)/p^a≤10D(p)/p. The fixed terminal block contributes its exact q^e and D(q)D(e). Enumerate every left and right configuration which could still have a total encoding greater than its product lower bound. Then append the terminal block to the right configuration and call the independently archived decimal suffix join. Exact modular inversion is valid because the right product is coprime to ten. Every full-width matching pair is checked by exact integer equality.

For q=41, the original exponent cap is fourteen. Parity-aware bounds eliminate thirteen and fourteen; all remaining twelve cases yield 932 full-width congruence matches and zero equalities. Thus, combined with the earlier complete 37-smooth search, any fixed point has largest prime at least 43. This conclusion applies to arbitrary multiplicities. The separate naïve Cartesian search for largest primes 7, 11 and 13 checks 2,818,011 pairs and reproduces every constrained search result.

The program even_square_integer.py independently replays the terminal quadratic search with cross-multiplied integer inequalities and a second tail construction. It reproduces exactly all 184 small prefixes, 122 optional tail primes, 50,735 tails and 148,747 discriminants at q≥1,000,000, with zero squares.

TrailingSingletonCount.lean proves the uniform implication from the previously derived width bound

    q^(10^j−2) < 10^(2s+j+7),  q≥5,  q≥s+1,  j≥4

to

    j·10^j < 2s+3j+7.

This proof is fully kernel checked, including the intermediate lower bounds q≥10^(j−1) and q≥10^j. Its receipt permits only propext, Classical.choice and Quot.sound. Deriving the width bound for the full prime-factor encoding remains part of the ordinary mathematical argument. The registered existence statement remains open.

Reproduction commands from this directory are

    python terminal_smooth.py 41 terminal-smooth-41.json
    python replay_terminal_smooth.py
    python even_square_integer.py 1000000 27309594 even-square-1m-independent.json
    python capture_native_receipt.py TrailingSingletonCount fb172a61f96c16d36e025fc948b136493e103bd3 singleton_count_of_trailing_width
