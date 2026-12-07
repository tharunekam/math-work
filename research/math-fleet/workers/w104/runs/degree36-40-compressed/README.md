# W104/W23: compressed original-field charts for degrees 36 and 40

Research only. Based on state blob 702d6e485e37b9fedab49cda017b42d0e18ad4d1 and prior orbit-signature proof e1c92ee34e2b0ed5f978e25827156a0f75974f98. This is an independent, substantially smaller certificate reconstruction of earlier ordinary equalities, not new priority, not an official filing, not a kernel-accepted upper bound. Preserve original W104 degree36 (runs/degree36/README.md, final.csv blob 154542aa91f26e706307f708ed6c9aa3aca63dfd), degree40 (runs/quadratic-census/FINITE-REPLAY.json), and W23 all-degree family credit.

## Exact chart

For n=36 impose the exact previous GF(2^12), GF(2^18) allowed-set restrictions; for n=40 use GF(2^8), GF(2^20). Restriction of an ambient derivative fibre is injective, and monomial powers restrict to the unit exponent mod 2^h-1. The previous signature-gluing theorem gives 13 and 3 signatures. Independently enumerate every compatible pair of residues by generalized CRT and lift to units mod 2^n-1; normalize by Frobenius rotations and then inversion. Inversion preserves DU for a permutation: swapping the inputs and outputs of the derivative equation exchanges its nonzero input difference and output difference. The resulting exact counts are:

|n|rotation orbits|fixed under inverse|reciprocal classes|known positive classes|negative keys|
|--:|--:|--:|--:|--:|--:|
|36|50544|4|25274|2|25272|
|40|185040|2|92521|1|92520|

The three degree36 family representatives are 262657, 11464452821, 34359738367; the degree40 inverse is 549755813887. The original one-subfield chart sizes were 1213056 and 1480320. The new two-subfield and reciprocal chart requires only 117792 negative certificates total. Every one was matched to a six-input original-field witness.

## Physical certificates and independent audit

Use sparse irreducible polynomials X^36+X^9+1 and X^40+X^9+X^3+X+1; independent Rabin tests (prime divisors of n) checked both. In the quadratic tower with trace-one u, for real a, x=u+a has x^q=x+1, so D(x)=Tr(x^d) is real. Combine these translation pairs with the real ground derivative histogram. A six-bit radix table and deterministic sample of 16384 trace-one translation pairs gives 25269/25272 degree36 witnesses (1919231 probes) and 92518/92520 degree40 witnesses (56270115 probes). Only explicit three-pair witnesses count; misses do not certify anything.

For three degree36 residuals, full trace scans and an additional random real-output search did not find witnesses. The previous exact final.csv SHA256 d89c614b5f8bcd331b2167dca05d1eef5a485d916eede1581e483c403bbe01b3 supplies them. Transfer into the new polynomial field via the original base root alpha=25786688689 satisfying alpha^18+alpha^7+1=0, eta=9749931801 and tower root u=63209041316 satisfying u^2+u=eta and u^(2^18)+u=1. The original tower coordinates (A,B) map to A(alpha)+B(alpha)u. All six inputs checked both at the original and chart-rotated exponent. Original W104 certificate credit preserved.

For the two degree40 residuals, use the earlier W104 norm-collision method in the new polynomial field. Rotate d to e=1+i(q+1); x^e=x*N(x)^i. Write x=A+bu with eta=u^2+u. For b not 0 or 1, N(x+1)=N(x)+b+1. With z=N(x)/(b+1), fixed imaginary output t=b(b+1)^i(z^i+(z+1)^i) gives a lookup of z-pairs. Solve (A/b)^2+(A/b)=N(x)/b^2+eta. The real output is A*t/b+(N(x)+b+1)^i; conjugation adds t. Group by real component mod this translation and check actual six inputs at d. The two rows were newly generated (23347 and 17815 examined norm candidates), not new priority on the finite values.

A separate scalar carryless implementation verified all 117792 six-input witnesses (706752 derivative evaluations). Separate direct CRT enumeration matched exactly the complete sorted negative keys in both models. The proof is conditional only on the exact previously audited local allowed lists and known all-degree positive families, not on any probabilistic search claim. Full kernel transport of all allowed sets, chart coverage and witnesses remains necessary. Five residual packets are staged for the existing PackedWitness canonical checker interface; the full corpus is retained in the attached reproducible archive, not uploaded as a Git blob.

## Pinned evidence

Archive SHA256: 0c53ae13add61f28acc41b467e9033e128b50fe1242d10a1ffbe8b0feab73d9f (8871893 bytes).
- allowed_extended.json: 9d80355f36b1f0645a04cba20d579678be6fa5451e1ab19bb46b5927131bec10
- chart36.tsv: c90f9c448e1bcc5b1cfad5f75bc0fdcc438db5f6627dc81a203e590028a204f7
- all36.tsv: 23126c898af0b611137834d4a6cf48a3734edd6ab168c607f7faf4765567f901
- chart40.tsv: 7d9df7410bfc37cdb47d1d01ac805225d926d9f9a4bd82ecff12e025f5bdeccf
- all40.tsv: bc29bbc5b05bd63fdfb8c43c6fd7278b048854f1f3edf07f344afd1a49f27bad

The archive contains exact source, independent verifiers, full raw certificates, old pinned residual table, all output logs, manifests and SHA256SUMS. The complete corpus is local. No local Lean installation; do not infer kernel acceptance from arithmetic replay or a smoke job. The canonical parent mismatch and original children hold remain intact. No sibling writes, no duplicate submission, no credential transmission.
