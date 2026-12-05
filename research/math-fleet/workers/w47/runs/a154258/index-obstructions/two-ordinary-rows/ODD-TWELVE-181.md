# A twelve-prime class first escaping at squared index 181

The odd input class 505085024310598125827 modulo 1170894544012341407490 obstructs every one of the 475 distinct eligible shifts on ordinary rows 2,4,5,7 with squared indices 2 through 180. At squared index 181 the row-5 shift is a unit. For the explicit integer

    900649404401694760513051199037964600232248758761118333080649918372695814557

the corresponding prime is 17279730585896014420391. Every eligible positive residual at smaller squared index in these four rows has a checked proper divisor. The prime has a recursive Lucas certificate in the accompanying JSON. The same progression has infinitely many actual inputs with exact minimum squared index 181 on these rows, by Dirichlet in this reduced prime residue; once the chosen prime is larger than the modulus every earlier forced divisor is proper. A universal twelve-prime cutoff, if one exists, is therefore at least 181.

Run `node verify-odd-twelve-181.mjs` for the exact integer check.
