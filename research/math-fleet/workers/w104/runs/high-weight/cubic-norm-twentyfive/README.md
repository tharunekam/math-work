# Cubic norm-25 and intersected exact subfield obstructions (2026-12-07)

Ordinary proof and independently replayed computation; not a kernel-accepted universal theorem. Complete restricted m=1..20, with m=22..26 excluded by descent as well; m=21 only partially excluded.

Let q=2^m, v=q²+q+1, d=25+kv, 0≤k<q−1. Since ord_5(2)=4, 5 cannot divide v: if 5 divides q³−1 then 4 divides m and v≡3 mod5. Unit eligibility is gcd(25+3k,q−1)=1. If 3 does not divide m, v≡0 mod7 and d≡4 mod7, so the restriction to GF(8) is Frobenius, with eight equal direction-one derivative inputs.

For an irreducible monic cubic C=X³+sX²+rX+c over GF(q), a root x has norm c and x+1 has norm c'=1+s+r+c. The direction-one derivative equals A x^25+B(x+1)^25 with A=c^k,B=c'^k. Let a1,a2 be the nonconstant coefficients of X^25 mod C and b1,b2 those of T=1+X+X^8+X^9+X^16+X^17+X^24 mod C. If (A+B)a_i+B b_i=0 for i=1,2, the derivative lies in GF(q). Its three conjugates and three translates are distinct, since translation by one commutes with Frobenius and cannot preserve an odd orbit without a fixed point. Thus DU≥6. The determinant a1 b2+a2 b1 has c-degree 13; it is a candidate filter, not a sufficient condition. Generic independent polynomial GCD and remainder checks verify the witnesses.

Exact m=1..16 census: 106502 eligible, 94358 linear subfield exclusions, 4024 irreducible cubic witnesses, 8114 ground-field six-input witnesses, four direct ambient negatives, two APN positives (m,k,d)=(3,2,171),(3,5,390), no exact four. Independent direct arithmetic validates exact key coverage and 48732 certificate derivative values (8114 ground rows + eight original-field rows), and 512 positive histogram pairs. The capped search makes no completeness assumption; every eligible key is accounted for by a verified witness or histogram.

For h|m with 3∤m/h, reduction modulo 2^(3h)−1 permutes the three norm-sum terms and k reduces modulo 2^h−1. Restriction cannot increase differential uniformity. Hence all keys are excluded when v3(m)=2 (h=9), or v3(m)=1 with 2|m (h=6) or 5|m (h=15). Otherwise, for v3(m)=1, k≡2 or 5 mod7 is necessary (h=3). The case 3∤m was proved above.

## Intersected small-subfield counting

For h|m, v≡3 mod R_h=2^h−1. Write A_h for the unit exponents of differential uniformity ≤4 in GF(2^h). Necessarily (25+3k) mod R_h is in A_h. Complete exact direction-one histograms (two distinct primitive polynomial models per degree with per-exponent agreement, plus independent carryless powers for h=7,9) give:
h=5: 25/30; h=7: 91/126; h=9: 135/432; h=11: 341/1936; h=13: 377/8190.
Each number is the ratio |A_h|/phi(R_h). Moduli are 37,41; 131,137; 529,539; 2053,2071; 8219,8231 respectively, independently irreducible. Direction scaling shows one nonzero direction suffices for a power map; doubling the histogram of even polynomial representatives counts both inputs of each translation pair.

Write q−1=3^e B, gcd(3,B)=1. Eligible count E=3^e phi(B), since the affine map k↦25+3k bijects modulo B and is automatically a unit modulo 3^e. Each odd h above dividing m has R_h|B; the R_h are pairwise coprime by gcd(2^a−1,2^b−1)=2^gcd(a,b)−1. CRT unit reduction is onto with constant fibres; the simultaneous necessary-test survival fraction is exactly the product of applicable ratios. If v3(m)=1, also multiply by 1/3 from the k mod7 restriction, coprime to those R_h (h=9 is not applicable). For v3(m)≥3 include h=9. This counts survivors of the tests, not actual DU≤4 exponents.

Examples (m,eligible,remaining): (21,1778112,428064), (27,113467392,35458560), (33,6963536448,408843996), (39,465193834560,7137894816), (54,14427626251714560,4508633203660800), (81,2043229787307479663640576,638509308533587394887680).

For m=6,9,12,15 all norm-25 unit keys are excluded; after Frobenius/inverse closure there are 2(3m) residue classes modulo v, disjoint from same-modulus closures of cores 3,5,7,9,11,13,17,19,21,23 by explicit integer enumeration. Unit reduction to v has equal-size fibres. In ambient degrees 36,54,72,90 this yields respectively 362797056,1977470703360,11992155102904320,48941464572000000000 additional exclusions relative to those specific norm residues. Other prior methods can overlap. Not unrestricted classification.

Local archive SHA256 8f115458f27bee4a254f80a6a1dad34546aa2dcbb5823f98bf71db5a724a8180; census 217e8ee9aa17dc823dcc53cefa9600e065ec15bd16736c0aa90700889ed9efe2; ledger d74a62383c498cf331026d2736ddac625d038671db9169b5f7c1f79c75923481; original raw packet a5f886874e378a68b171f12b1f17d2a7f960388d802efa24a617bb32669409f1; generated unverified abstract Lean core 6dc96f87b4b06a25a81d12328911f597928abc8f90f9a5cb989991a0ccbef296. Full sources, witness corpus, two-model histogram tables and SHA manifest remain in local reproducible archive. No official filing or attribution claimed. Current canonical R1 is 24a1973c80bfc3b5abe949d11951e4748d931007, not signed fca9c3e9901d6656f5808efe1e2b0d30591d28d9; preserve dependent hold and W95 owner.
