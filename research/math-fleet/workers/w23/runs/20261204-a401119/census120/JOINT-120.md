# What the degree-20 and degree-24 results force for 120 | n

Let `n>0` be divisible by 120. Suppose `d` is in the canonical admissible range, coprime to `2^n−1`, with differential uniformity four. The even-dimensional subfield restriction gives admissible exponents `d mod A` and `d mod B` in degrees 20 and 24, where `A=1048575`, `B=16777215`. The degree-20 pointwise census leaves the rotations of `983039`, `1057`, and `370027`; the degree-24 census leaves the rotations of `−1` only. Put `L=lcm(A,B)=1172811214575`. Their common modulus is `gcd(A,B)=15`.

The following representatives synchronize the two restrictions. Each entry in the middle column is in the degree-20 orbit just stated. The right column is `B−1` throughout.

| Residue modulo L | Residue modulo A | Residue modulo B |
|---:|---:|---:|
| 1172811214574 | 1048574 (ordinary inverse) | 16777214 |
| 2365587314 | 2114 (twice 1057) | 16777214 |
| 827737456454 | 740054 (twice 370027) | 16777214 |

If `r` is the applicable representative, there are rotations `i,j` with `2^i r≡d mod A` and `2^j r≡d mod B`. Modulo 15, `r` is a unit and 2 has order 4. Thus `i≡j mod4`. The ordinary Chinese remainder theorem on the indices, with `gcd(20,24)=4`, supplies a single `k<120` with `k≡i mod20` and `k≡j mod24`. Therefore `d≡2^k r mod L`. The same argument with the two orbit presentations reversed gives a Frobenius rotation of the actual degree-`n` exponent congruent to `r mod L`.

The three 120-term rotation sets are disjoint and each contains 120 distinct residues. Independently, the 60 allowed residues modulo A and 24 allowed residues modulo B each lie over the four rotations of `−1 mod15`. For each common residue there are 15 left choices and 6 right choices; equal residues modulo 15 are exactly the compatible pairs. Hence `4×15×6=360` admissible *candidates* modulo L. This is a necessary condition, not a sufficiency statement for differential uniformity four in any higher dimension. As `L=9·25·7·11·13·17·31·41·241`, `φ(L)=398131200000`. The surviving fraction of the reduced residue classes is exactly `360/398131200000=1/1105920000`.

Packet 145, manifest `fd0505a23ca2841a58021b449715a5a00e6fa2be`, contains the actual positive-integer field and coprimality hypotheses above. It includes the mathematical sources for the degree-20 and degree-24 pointwise classifications, rather than assuming either. The 1,288 degree-20 numerical rows were parsed and compared with the 12 original lists; the 360 earlier w10 degree-24 rows were compared verbatim with packet 110. One direct pointwise subfield result replaces the unnecessary detour through the scalar value `a(8)`. To avoid the degree-36 packing timeout, each of four ordinary modules checks exactly two of the eight expensive degree-12 witness proofs and three existing degree-24 segments. The first two modules additionally check 672/616 degree-20 rows. The resulting 254 source declarations passed the original static preflight; this record is not a Lean acceptance receipt.
