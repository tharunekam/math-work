# Quartic input reconstruction at the sixty terminal states

I verified the reconstruction and the four bounded receipts for a quartic input polynomial with cubic triangular output index in the strict denominator-three plateau. The computation pairs all sixty known terminal states with normalized positive leading output coefficients \(1\le s_3\le1000\). Within this rectangle the other coefficients remain unrestricted, and no candidate passes the signed first group. Neither endpoint is globally bounded by this computation.

## Input representation and complete reconstruction

Normalize \(R=r_0+r_1X+r_2X^2+r_4X^4=\pm(2P+3)\) by \(r_0>0\), and \(S=s_0+s_1X+s_2X^2+s_3X^3\) by \(s_0\ge0\). As in the earlier quartic proof, all \(s_1,s_2,s_3\) are positive and \(r_1r_2r_4\ne0\). Scale descent reduces the leading input magnitude to \(|r_4|=q10^j\), \(q=2,4,8\), \(0\le j<4\), preserving the constants. If the original scale was larger, the leading output coefficient also descends by \(10^{3h}\). Accordingly each single batch constrains the **normalized** \(s_3\). The combined interval from one also covers every unnormalized \(s_3\le1000\) whose terminal state is represented.

The parity identity \(S^2+S\equiv(R-r_0)/4\bmod2\) at the six internal positions gives even \(s_3\), \(s_2\equiv r_4/4\), \(s_1\equiv r_1/4\), and \(s_1+s_2\equiv r_2/4\bmod2\). The odd leading values are mathematically excluded, so the executable can iterate just the even ones. Both input signs appear at the top. The high-word routine reconstructs \(r_2=-4E_6/r_4\) from \(B_6=5s_3^2\) and each top boundary digit. Its divisibility restrictions \(4\mid r_4\), \(20\mid r_2\) and \(5\mid r_0r_4\) are necessary from the coefficient filters.

For each possible digit after group three, the known signed \(E_4=-(r_2^2+2r_0r_4)/8\) determines both its unsigned value and the digit after group four. The equation \(M=B_4/5=s_2^2+2s_1s_3\) gives the complete positive range \(1\le s_2\le\lfloor\sqrt{M-2s_3}\rfloor\). The program tries every square-root residue modulo \(2s_3\), with a zero residue starting at the first positive multiple. The exact value \(s_1=(M-s_2^2)/(2s_3)\) is then a positive integer. The strict filter \(M>2s_3\) is justified by \(s_2>0\).

Writing \(c=r_1/4\), one has \(5\mid c\) and \(c\equiv s_1\bmod2\). For any given starting digit, the lowest three digits of an unsigned word determined by signed \(E\) depend only on \(E\bmod1000\). At each of the first three places the next digit is the old digit plus the signed remainder modulo ten, and division of the residual by ten preserves the remaining congruence. This includes negative \(E\). I checked all 1,000 residues, ten starting digits, and the four changes by \(-101000,-1000,1000,101000\), obtaining all 40,000 agreements.

The program tests every possible \(c\bmod1000\) consistent with five-divisibility and parity. For groups one and five it uses the prescribed starting digits. For groups two and three it permits any starting digit at this stage. Consequently these preliminary tests can admit extra candidates but cannot lose valid ones. Inverting the complete \(B_5=10s_2s_3\) between its two known endpoints then gives \(c=-E_5/r_4\). The terminal seam and groups one to three are checked in their actual order with signed values
\[
 -r_0c,\qquad -2c^2-r_0r_2/4,\qquad -cr_2 .
\]
The starting units digit and the end of group three must match their selected values. A putative hit finally requires \(3\mid r_0+r_1+r_2+r_4\), equivalent to \(3\mid P(1)\). Replacing the high-word cache by a bounded cache changes performance only.

## Finite evidence and limits

The common terminal receipt contains 60 distinct rows at 57 terminal indices. Its previously replayed scan exhausts odd positive \(r_0\le10^8\), which guarantees every \(0\le s_0\le15{,}811{,}387\). Selected rows beyond the latter endpoint are also present. I checked the four receipt digests and every source hash field against the local frozen files, verified the consecutiveness of the inclusive intervals and their empty hit lists, and replayed 1–100 to equality of the entire JSON. I did not rerun the remaining three intervals.

| Normalized \(s_3\) | Top rows | Middle square choices | Low three digits pass | Signed group five passes | Complete hits |
|---|---:|---:|---:|---:|---:|
| 1–100 | 314 | 1,073,244 | 1,039 | 168 | 0 |
| 101–250 | 514 | 4,007,122 | 424 | 55 | 0 |
| 251–500 | 782 | 10,006,185 | 12,010 | 777 | 0 |
| 501–1000 | 1,944 | 39,782,765 | 12,922 | 1,473 | 0 |
| **Total** | **3,554** | **54,869,316** | **26,395** | **2,473** | **0** |

The top-row count precedes pairing with the terminal rows and the terminal-dependent five-adic check. The signed group-five counts are occurrences before the full lower check. None passed the first group. This is ordinary mathematical and computational evidence for one bounded region. No Lean or official checker ran, and the original A087597 question remains open.

| Reviewed item | SHA-256 |
|---|---|
| [Construction note](../fresh-positive/quartic-terminal-construction.md) | c89117a9f2ecf6ff92a7dbb3c019c5b280559e94b4ca43fd4a4d80bce5ab4e8a |
| [Reconstruction program](../fresh-positive/quartic_terminal_reconstruct.py) | 8dace48b409f18d3137cdac20a3639a79756d632b7a8e48b44d178e5890c1c96 |
| [Sixty terminal states](../fresh-positive/cubic-terminal-100m.json) | aae592a997476f2a73d8dadf087288367393fcb464b90ea53664380ba77fcab2 |
| [1–100](../fresh-positive/quartic-terminal-001-100.json) | 8ee39f7a30867504a395906b177274de8946a4400d27f035972c67347b2e599a |
| [101–250](../fresh-positive/quartic-terminal-101-250.json) | b54fca539e6dd0fdf6a78e5099a34bc17d890068e956339578c4b4ef7143a018 |
| [251–500](../fresh-positive/quartic-terminal-251-500.json) | 245593bea6c97a85041b67bc106b82aff3598f8a182cf297439a0a3534fbb963 |
| [501–1000](../fresh-positive/quartic-terminal-501-1000.json) | a34f48ef0185b32b023f588f6023b42352c9a873216e8f89b29f9e31094f887c |
