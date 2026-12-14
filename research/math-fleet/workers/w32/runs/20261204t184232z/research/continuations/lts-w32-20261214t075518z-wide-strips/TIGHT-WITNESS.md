# Strict improvement with actual radius and actual color cap

The initial two-by-two witness in VANDERMONDE.md used an ambient radius larger than the actual occupied radius, and the improvement disappeared after truncating by color size. Here the same five width-two strips give a genuine three-by-three witness. The entire eligible disk of squared radius 1197 consists of six points, partitioned as A={(-24,-30),(0,0),(1,0)} and B={(-1,-1),(0,1),(39,27)}. The exact complete squared-distance matrix, with this ordering, is

    703   793   3627
      1     1   1197
      3     3   1147

Every selected prime occurs as a divisor of an actual label; the spectrum is primitive (1 is attained). All five primes are below the actual diameter bound 2 sqrt(1197). For the target pair (-1,-1),(0,1) the bisector is y=0, primitive step (1,0). The integer parameter diameter bound is floor(2 sqrt(1197))=69, and the allowed residues at every prime are exactly {0,1}. The former CRT subset cap is 4 and remains 3 after truncating by |A|. The Vandermonde lower product for three pins is 1983163, exceeding the exact upper bound 69*34*35=82110, so the new bound is 2, attained by the two pins (0,0),(1,0). Thus the improvement survives both the actual-radius choice and the actual color-size cap. This is a finite strictness witness, not root compression. The separate replay enumerates the disk using coordinate bounds |x|,|y|≤40 (which follow from N≥3x²/4 and N≥3y²/4). The new Lean declarations are staged separately, not included in the running 1300-declaration checker.
