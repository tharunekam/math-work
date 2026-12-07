# A complete affine high lift using a genuinely mixed prime

For one CRT refinement of the stage-16 multiplier, every exponent pair

```text
k = 9 + 369729360 u,   l = 1 + 369729360 v,   u,v ≥ 0,
```

has a fixed proper prime divisor of 1 + m·2^k·3^l once the multiplier representative exceeds the finite divisor pool. The construction preserves all 166,289 previous residue prescriptions and is compatible with the existing centered power progression. In particular the previously uncovered pair (9,1) is repaired simultaneously with the entire infinite lift cell. These claims concern this cell and the old covered families.

The 85 added prime divisors comprise 41 rows at the new high coordinate 41, 43 rows at 43, and one row on both. The original ordinary period coordinates enter the first 84 rows through a factor h dividing 369729360. The low phase is fixed to the value at (9,1), so it applies throughout the displayed cell. In the high plane modulo q, a row of finite slope d vanishes on k+d l=0, and the infinite slope denotes l=0. The q=41 rows use every projective direction except d=24. The q=43 rows use every direction except d=6. The omitted nonzero lines have 40 and 42 points respectively, leaving 1,680 pairs of high points uncovered by the two selected single-coordinate pencils.

The new prime 3527 has joint order 1763=41·43, with 2 a generator and 3=2^393 mod 3527. The remaining simultaneous conditions imply 41 | k+393l and 43 | k+393l. Thus 3527 divides 1+m·2^k·3^l on the whole joint remainder when m=−1 mod 3527. This prime is essential within the displayed 85-prime certificate. Other available primes can form complete single-coordinate pencils on other periods; this construction makes no minimality claim about the 85 rows or their period.

For the single-coordinate rows, with joint order e=qh and gcd(q,h)=1, project F=2^9·3 onto its h-order component by raising F to q·inv(q mod h). Give m the residue minus the inverse of that component. The residue has order dividing 2h. The old centered degree E is coprime to 2h, so raising m to inv(E mod 2h) gives the new root x. At p=3527 the root and multiplier residues are both −1. The accompanying 427-digit CRT pair for x makes these 85 local prescriptions simultaneous. Distinctness from the old 166,289 primes permits the new CRT pair to be appended to the previous root progression. The Hermite normal form of the intersection of the displayed 84 low activation kernels is precisely the square lattice with both periods 369729360.

```bash
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_mixed_pencil_41_43.mjs /tmp/w74-7735.json
```

The checker recomputes every multiplicative order, high direction, low character, root and multiplier congruence, CRT residue, lattice basis and finite product of directions. The separate Lean modules `MixedPencil4143Data.lean` and `MixedPencil4143.lean` encode the actual arithmetic certificate and its nonprimality implication for every multiplier in the new linear CRT progression. The larger original progression enters the mathematical compatibility argument above.
