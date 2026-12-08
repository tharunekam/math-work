# Exact ground-output folding for inverse-ground torus lifts

W104/W23 research only. Preserve all prior contributors' credits. No registered slot, unrestricted equality or priority claim.

Let q=2^k, K=GF(q), E=GF(q^2), s odd dividing q+1, T the subgroup of order s, and L=(q-1)s. For positive unit d=-1 mod (q-1) write d=(q-1)t-1 mod L and e=d mod s=-2t-1 mod s. Restrict to x and x+1 either zero or roots of X^L=1. Set D(x)=x^d+(x+1)^d.

Outside K, U=x^(q-1), V=(x+1)^(q-1) are distinct nonidentity elements of T. Conversely x=(V+1)/(U+V), x+1=(U+1)/(U+V) gives precisely these slopes, by U^q=U^-1 and V^q=V^-1. Swapping U,V translates x by 1; q-Frobenius inverts both. Thus unordered slope pairs biject with outside translation pairs.

Define A(U)=(U+1)(U^t+U^(-t-1)). Since x^d=U^t/x and (x^d)^q=U^(-t-1)/x, we have
D(x)^q+D(x)=(U+V)(A(U)+A(V))/((U+1)(V+1)).
All denominators and U+V are nonzero. Consequently D(x) is in K iff A(U)=A(V). For U=w^2, A(U)=(w+w^-1)(w^e+w^-e), invariant under inversion. The trace-one pairs correspond exactly to V=U^-1; x=1/(U+1), D(x)=A(U). Two distinct inverse classes with equal A have four cross unordered slope pairs, split into two q-Frobenius orbits of size two. Representatives (U,V),(U,V^-1) each contribute two distinct translation pairs to a ground output computed as (U+V)(U^t/(V+1)+V^t/(U+1)). These outputs need not agree with A or one another. Count all cross orbits and trace-one pairs without duplicates: this is an exact outside ground-output histogram.

For each y in K nonzero, add one ground translation pair if y=1, and another if Tr_K/F2(1/y)=0 (the roots of z^2+z=1/y). They are disjoint. For y=1 there are two ground pairs if k is even, one otherwise. No y=0 fibre for a unit exponent. Twice the total pair count is the exact ground-output fibre size on the restricted subgroup. At least three pairs excludes d. In particular one outside pair suffices for y=1 and even k. No new witness in this census required the latter enhancement.

Group inverse classes by A, and enumerate only cross pairs within a class; O(s+sum b_j^2) field operations per residue for class sizes b_j, plus final trace/inversion costs. This does not rule out non-ground-output collisions. If s divides 2^m+1 with minimal k=ord_s(2)/2 and 2^k=-1 mod s, m is an odd multiple of k. The earlier period-transfer theorem preserves all six witness derivatives in the ambient field for every inverse-ground lift with matching torus residue, and q-Frobenius covers its negative. Missing witnesses are not positive classifications.

## Exact computation

All eligible s<=999 with k=2..77 and residual unit residues not excluded by the preceding mixed-sign, prime-power and composite sieve were processed (92 moduli, 10610 residues). Found 709 six-input witnesses, 9901 without a ground-output witness. Independent full-product scalar polynomial audit checked 46 irreducible models, 4254 period conditions and 8508 original derivatives for both signs. 4963 separation inverses verified. A separate direct scalar slope census compared exact ground-output histograms in 74 exponent cases (206039 direct pairs, 2383 ground pairs), sampling original powers every 127th pair. An earlier direct original-power census was interrupted after at least 143 matching cases; partial log retained.

Prior CRT baseline reproduced in all 76 half-degrees, with direct enumeration of the combined union for m<=18. 4434592224855717696467 additional restricted normalized rotation classes across 35 dimensions relative only to the preceding mixed-sign/prime-power/composite union. May overlap other earlier sieves, especially reciprocal-fixed and small unrestricted classifications. In particular e=+/-1 mod257 is necessary for m=8 mod16, already implied by earlier degree16 work. No new priority claimed.

Local reproducible archive ground-output-fold-20261208.zip sha256 fb116a05abbd572b34f829c6a46afbec66694019d38e5f982d485e35562cf5b0; corpus b6e9f87400f6107573a2a447af4228fa299445c2f1eb6c0339c94489fc2189fd; counts e4fa4ead3082de3c12ccceee3ff43d041db908dc1e46e7116aa96b8990f88d1e; Lean manifest 9141d3fb173961df1f02fefd47462a17e66f24c5dabd4dbc378396cb95b9b22b. Full corpus and 46 generated modules (709 concrete bounds) retained locally. No local Lean. The sample is uncompiled. Existing degree28/30 canonical joins retain priority. The general folding and period-transfer theorem is ordinary mathematics, not Lean accepted. Universal H4 remains open.
