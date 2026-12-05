# Exact results for six nonaligned ground rotations

Let m≥2 be even, with q=2^m, and suppose the unit-circle exponent is r=±(2^s±1), with arbitrary s. The table gives every differentially four-uniform permutation power for the indicated ground exponent b. Entries r≡±t are taken modulo q+1 and include both conjugates. Simultaneous inversion transfers the whole result to the reciprocal pair of restrictions.

| b | At m=2 | All further cases |
|---:|---|---|
| 10 | r≡±2 mod 5 | none |
| 20 | r≡±1 mod 5 | none |
| 34 | r≡±2 mod 5 | m=6 and r≡±2 mod 65 |
| 40 | r≡±2 mod 5 | m=6 and r≡±32 mod 65 |
| 68 | r≡±1 mod 5 | none |
| 130 | r≡±2 mod 5 | m=10 and r≡±2 mod 1025 |

For m=2 these are exactly the four binary-Frobenius rotations of inverse in GF(16). For m≥4 all the survivors are ordinary Bracken–Leander powers up to Frobenius. If the two bits of b are at positions a<c, the ground derivative has kernel size 2^gcd(c−a,m), while its permutation condition forces m/gcd(c−a,m) odd. Thus only m=2p with p odd and gcd(c−a,m)=2 require work.

For each b let L=ceil(log₂ b). The ever-valid symbolic argument for the middle offsets in RELATIVE-ROTATIONS.md has its unit constant phase for every case. The bounds below are direct finite calculations of the exact phase rank sums over all offsets −2≤s−p≤L+2, all two signs, values of the trace bit, and odd p modulo four. They sharpen the bound in the general theorem.

| b | Greatest rank sum | Regular-endpoint cost bound | First odd p covered |
|---:|---:|---:|---:|
| 10 | 798 | 1 | 21 |
| 20 | 1640 | 0 | 23 |
| 34 | 3198 | 1 | 25 |
| 40 | 3296 | 0 | 25 |
| 68 | 6536 | 0 | 27 |
| 130 | 12798 | 1 | 29 |

At and above those thresholds the bound 8N≥Q−B√Q−E is positive, with Q=2^p. The low- and high-shift inequalities in RELATIVE-ROTATIONS.md hold there as well. Each smaller odd p≥3 is dealt with directly and is present in the JSON evidence. We reduce 2^s modulo q+1 up to sign and discard the nonunits. A dyadic torus residue ±2^i normalizes the ground exponent to 2^(m−i)b modulo q−1, which gives the known positive precisely when this equals 1+2^(p+1) modulo q−1. This includes dyadics that occur at the ends of the signed family. For nondyadic torus residues we found 2194 explicit six-input exclusions and checked all 13164 original derivative values. Two additional small residuals were checked by full direct enumeration: b=40, r=7 in GF(4096) has maximum 12, and b=68, r=9 there has maximum 12. Their maximum fibres and inputs are in small-residuals.json.

The search works in GF(2^p)⊂K⊂GF(q²) with the recorded primitive binary polynomial and two explicit quadratic generators. For a trace-one norm z it uses the squared value z^(b−1)(Sₛ(z)+δ)²/z^(2^s), independently solves the ground Frobenius-difference equation and X²+X=z, then tests six distinct original powers at a common output. The archive retains decimal strings for the largest inputs, including fields of degree 108. The proof depends on the successful witnesses, never on failure to find a witness. Run `node check-even-finite.mjs` to regenerate all cases and both full-field residuals.
