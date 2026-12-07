# Ordinary factors preceding a five-digit cubed prime

Suppose a fixed point of the prime-and-exponent decimal encoding has five distinct prime factors and ends in the block for q³, where q≥10000. Then the second, third and fourth prime factors each have exponent one. The first prime also has exponent one unless it is 3², 3³ or 7².

The prior bound q<40000 makes the width of the terminal block B=10⁶, hence B/q³≤10⁻⁶. The code ends in 3, so 2 and 5 do not divide the input. The first block plus one divided by its prime power is at most 32/3. Each subsequent ordinary block on p has width divided by pᵃ at most 10D(p)/p≤100, for D(p)=10^digits(p). At multiplicity at least two this is at most 100/p, using D(a)≤10p^(a−2). The corresponding bound for three or four in place of two also holds. For a<10 it follows directly. For a≥10 one uses D(a)≤10a and a≤3^(a−4), with induction from a=10.

If a noninitial prime p≥11 were repeated, the strict upper bound on code/product would be (32/3)/p<1. The only remaining noninitial candidate for repetition is 7, necessarily preceded by 3. At exponent at least two its own width/product is at most 100/49. The total ratio is then less than (32/3)(100/49)100²·10⁻⁶=32/147<1.

For a repeated first prime p, the ratio between the first block plus one and its prime-power value is at most 10(p+1)/p², hence at most 120/121 when p≥11. With p=3 at exponent at least four this bound is at most 40/81. With first p=7 at exponent at least three it is at most 80/343. Each upper bound is below one and the remaining ordinary widths plus the terminal block together multiply it by at most 100³·10⁻⁶=1. These cases cannot give equality.

For the three remaining repeated leading blocks, the exact leading ratios are 33/9, 34/27 and 73/49 respectively. Each gives the sharper integer inequality q³ < 10¹² times that ratio. The maximum integer q allowed in the three exceptional cases is respectively 15,420, 10,798 and 11,421. Without restricting the initial factor further, the maximum is 22,012.

## Two exhaustive reconstructions

Write the four ordinary primes in increasing order as p₁,p₂,p₃,p₄. Let Q=q³, b=10q+3, Aᵢ=10D(pᵢ), bᵢ=10pᵢ+1, and X=10Z+1 for the complete prefix ending in p₂¹. For a fixed suffix pair, the encoded number is ((X A₃+b₃)A₄+b₄)B+b. Necessarily 3Qp₃p₄<320000 D(p₃)D(p₄)B because the first two gain bounds are 32/3 and 100. Both readers check this necessary inequality exactly.

The first solves for Z modulo Q by inverting 10A₃A₄B. The whole possible Z interval lies below Q. Indeed Z≤(10p₃+2)D(p₃)+p₃, which each evaluated row checks by exact comparison. Reconstructing Z therefore determines every possible prefix. Each parsed prefix is tested as two ordered primes with an allowed first exponent, and the complete decimal number is compared to its prime product.

The second instead uses T=p₁^a p₂. The last nine digits of the encoded number equal those of b₄ B+b, since A₄B is divisible by 10⁹. Hence T is uniquely determined modulo 10⁹ upon inverting p₃p₄Q. Its complete positive range lies below max(49,p₃)p₃ < 10⁹ because q≤22,012. The reader reconstructs the product N=T p₃p₄Q and checks all digits of the suffix, followed by the prefix. Decimal multiplication modulo 10⁹ uses a base-10,000 split into integers within the exact JavaScript Number range. Large products and final word equalities use BigInt.

Each reader visited 236,563,607 eligible suffix pairs for 1,236 terminal primes. The first obtained 302,362 residues within its prefix range and 17 admissible full prime lists, none fixed. The second obtained 13,977,436 cofactors inside its size range and zero matches to the full suffix. The positive controls plant 810 exact congruence reconstructions and test a one-unit perturbation in each case. They test the arithmetic identities separately from the exhaustive true-input search.

Run `node cubic-five-digit.mjs` and `node check-cubic-ranges.mjs` in this directory for the complete five-prime verification. The lower-range receipt also has 5,200 independent direct interval controls. Combined with [the other arities](congruence-diagonals.md), these ordinary integer certificates yield e≤k−3 for every fixed point with k≥5 distinct prime factors. A machine-checked Lean theorem about these exhaustive loops is still outstanding.
