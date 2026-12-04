# An 18-bit counterexample to the first fitted energy

The first candidate in `conditioned-potential-search.json` decreases
strictly on all 1024 tested inputs below 2^17 surviving six two-step
returns. It does not extend uniformly to higher tails.

With F(X)=(X>>1) xor (X or (X<<1)), take X=141643. Then

    X, F²X, F⁴X, F⁶X, F⁸X, F¹⁰X, F¹²X
    = 141643, 804931, 3310493, 13151691,
      52506595, 210635829, 840414173.

All seven integers are odd, so this seed satisfies the proposed six-return
admissibility condition. The exact stored energy has E(X)=47 and
E(F²X)=66, an increase of 19. The sole positive input contribution is the
length-8 block 2 at start index 16 with weight 47. The positive output
contributions, as (start, block, weight), are

    (0,67,2), (4,132,11), (8,72,17),
    (10,18,18), (12,196,12), (15,24,6).

The adjacent JSON copies the exact sparse candidate weights, binds the
unchanged original training artifact by SHA256, and records all arithmetic.
This is an exact integer computation and a clearer falsification than the
earlier 141-bit example. It is not a proof or disproof of Q01 and does not
exclude all energies in the future-conditioned class. The training artifact
and its original larger counterexamples are preserved unchanged.
