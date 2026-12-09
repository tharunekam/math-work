# Quartic reconstruction at a fixed linear input coefficient

For each fixed nonzero **primitive linear input coefficient** \(r_1\), the algorithm reconstructs every denominator-three quartic plateau identity with cubic triangular output index. It imposes no search bound on the terminal \(r_0\) or \(s_0\), the leading output coefficient \(s_3\), or the remaining interior coefficients. The source receipts exclude \(1\le |r_1|\le6000\) in this class. The original infinitude problem remains open.

## Recovering the other coefficients

Write \(R=r_0+r_1X+r_2X^2+r_4X^4,\ r_0>0\), and \(S=s_0+s_1X+s_2X^2+s_3X^3,\ s_0\ge0\). The established support, sign and coefficient restrictions give \(s_1,s_2,s_3>0,\ 20\mid r_1,r_2,\ 4\mid r_4\). In particular \(r_1,r_2,r_4\) are nonzero. Scale descent reduces \(|r_4|\) to \(a10^j\) with \(a=4,2,8\) for top digit \(2,5,8\) respectively and \(j=0,1,2,3\). Removing the one value incompatible with \(4\mid r_4\) gives eleven magnitudes. The program uses both signs of \(r_1,r_4\). Under integral scale descent the linear coefficient also changes, explaining the restriction on *primitive* \(|r_1|\).

At fixed \(r_1,r_4\), all ten possible starts \(d_4\) of group five are tried. Its signed value \(E_5=-r_1r_4/4\ne0\) uniquely determines \(B_5\) and the next digit. Every positive pair \(s_2,s_3\) with \(10s_2s_3=B_5\) is visited by factoring \(B_5/10\) and taking all positive divisors for \(s_3\). The zero-product case cannot occur, because a zero unsigned group would force \(E_5=0\). Inversion of \(B_6=5s_3^2\) to the required leading digit yields \(r_2=-4E_6/r_4\) with exact divisibility. The parity tests use \(2\mid s_3,\ s_2\equiv r_4/4,\ s_1\equiv r_1/4,\ s_1+s_2\equiv r_2/4\bmod2\). They are the corresponding four coefficient consequences of the signed and unsigned parity identity.

Each candidate digit \(d_2\) determines \(B_3,d_3\) from \(E_3=-r_1r_2/4\). Define \(v=(B_3-5s_3)/10\). The equation \(s_0s_3+s_1s_2=v\) requires \(v>0\). With \(g=\gcd(s_2,s_3)\), exact division by \(g\) and modular inversion enumerate the single class \(s_1\bmod(s_3/g)\), including the case of modulus one. The loop starts at the first positive representative, uses \(s_1\le v/s_2\) and then determines \(s_0\).

The second cutoff is also necessary. Put \(y=2s_0+1\). The terminal identity gives \(r_0^2\le10y^2-1\). By \(B_1\le19|E_1|\) one has \(20ys_1\le19r_0|r_1|<19\sqrt{10}\,y|r_1|\). Thus the program's integer cutoff \(\lfloor\lfloor\sqrt{3610r_1^2}\rfloor/20\rfloor\) retains every positive integral \(s_1\). Equality with the unrounded irrational bound is impossible for nonzero \(r_1\).

For each candidate pair the unsigned fourth group is \(B_4=5(s_2^2+2s_1s_3)\). With \(U=\lfloor\sqrt{10y^2-1}\rfloor\) the equation \(8E_4=-(r_2^2+2r_0r_4)\) gives
\[
 r_2^2-2U|r_4|\le8B_4\le19(r_2^2+2U|r_4|).
\]
The first inequality follows from the triangle inequality and \(B_4\ge|E_4|\), even when its left side is negative. The second follows from \(B_4\le19|E_4|\). After checking endpoint reachability, every signed path between \(d_3,d_4\) gives \(r_0=(-8E_4-r_2^2)/(2r_4)\), tested for exact positive odd integrality and the bound \(U\). The units digit is uniquely \(((9-r_0^2)/8)\bmod10\) because the signed terminal word, like \(B_0=5s_0(s_0+1)\), has a zero final decimal digit. The final pass checks the terminal, groups one and two, and the prescribed \(d_2\). It tests \(3\mid R(1)\) before forming an output. This completes every signed group and boundary. The separate reachability calls discard no word accepted by the full path check.

## Four original receipts

I rechecked the hashes of all five source dependencies recorded in each receipt and the exact coverage of the four inclusive intervals. The driver skips magnitudes not divisible by twenty, which are already excluded arithmetically. I also replayed 1–200 against the frozen implementation and matched its complete JSON with exit zero and empty stderr.

| Primitive \(\lvert r_1\rvert\) | High choices | Central choices | Positive odd terminals | Exact terminal equations | Hits |
|---|---:|---:|---:|---:|---:|
| 1–200 | 1,456 | 2,296 | 135 | 2 | 0 |
| 201–1000 | 10,118 | 37,114 | 1,272 | 0 | 0 |
| 1001–3000 | 32,278 | 236,712 | 6,440 | 0 | 0 |
| 3001–6000 | 56,660 | 656,224 | 16,690 | 0 | 0 |
| **Total** | **100,512** | **932,346** | **24,537** | **2** | **0** |

The largest \(s_3\) among the high choices was 9,566,000, an observed intermediate maximum. No bound of that size is an input to the search. Ranges after 6000 are tracked separately. This audit used no Lean or official checker.

| Reviewed item | SHA-256 |
|---|---|
| [Construction note](../fresh-positive/quartic-linear-construction.md) | 486af4610900256f4a56e25a878ac8914d157631c23b35188c2b751e35234504 |
| [Exact program](../fresh-positive/quartic_linear_reconstruct.py) | 2636352fed770efb4a4805aceaf2752f80af0d86fb8521560de207ec898e5112 |
| [1–200](../fresh-positive/quartic-linear-001-200.json) | 922e2736b5c1881218a27247d810bda71cc9f180d5c8d47a005be331b562447c |
| [201–1000](../fresh-positive/quartic-linear-201-1000.json) | 2ef83b927698ed4471a0138559d6e8502d6e8648206e399bcb6b815d836ac398 |
| [1001–3000](../fresh-positive/quartic-linear-1001-3000.json) | fea66785566c76813961eba6c412e8a379a15f642517beaae08e7013e58af0a3 |
| [3001–6000](../fresh-positive/quartic-linear-3001-6000.json) | ee5ad02b6808be102c3551bd8cf5bd1551757cbc403e1eebeafc3cf095144f39 |
