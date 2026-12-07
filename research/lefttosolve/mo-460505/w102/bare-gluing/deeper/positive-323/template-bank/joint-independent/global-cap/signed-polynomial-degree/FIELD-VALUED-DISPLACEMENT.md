# Degree constraints for a field-valued signed displacement

This computation concerns the candidate translation completion of specimen 323 on the additive group of the field with 2,187 elements. Its displacement F takes values in the same field. Input and output trits are transported by the same linear map. We use the normalization F(0)=0.

## A bound in all linear field coordinates

The 109 vector hosts have nine nonshort projective directions apiece; each nonshort direction belongs to exactly one such host. Of the 1,093 ambient directions, 112 are therefore short. Both nonzero representatives of each short direction are roots of F. The zero vector supplies a further root. The original 108 nonzero signed labels ensure F is a nonzero function. Because F(−x)=F(x), its unique ordinary polynomial of degree at most 2,186 is even. Counting 225 distinct roots and taking the next even degree gives degree at least **226**.

The interpolation polynomial through the 109 observed squares and the origin always has ordinary degree ≤218. Every such least-degree extension of the bare data is therefore too small to be the geometric displacement. In all 312 catalogue-coordinate power bases, interpolation without the origin has exact degree 216. Enforcing the origin gives degree 218 in 311 bases and degree 216 in the quotient with lower modulus code 1988. The latter is the sole free-origin polynomial whose constant term already vanishes. Newton interpolation and the leading moments of the Lagrange basis agree on each complete row, including leading coefficient and origin value.

## The signed Steiner identity

For a nonzero displacement input d, let z be the third point of the line through 0 and d. Its signed total is t=d+z. The same line has oriented differences d, z−d and −z. In characteristic three the last two equal d+t and d−t. All three differences therefore have the same signed displacement t. Consequently F(d+F(d))=F(d−F(d))=F(d). A single violated equality excludes a proposed polynomial.

## One compulsory native support

Write a candidate even polynomial as F(X)=g(X²). Fix a catalogue power basis, and let A be the interpolation polynomial on the 109 original squared directions and the origin. Let Q be the monic polynomial with these 110 distinct roots. Every extension has g=A+QR. The 515 remaining signed tables on compulsory support 19 each supply ten new squared directions, where R has prescribed values (t−A)/Q. For ordinary degree at most 238, R has degree at most nine. Each table therefore allows exactly one candidate before imposing the Steiner identity.

Every one of the 160,680 candidates across the 312 presentations fails that identity. A counterexample is available already at physical direction 12 in 160,595 cases, at 13 in 82 cases and at 14 in three cases. In the presentation of modulus code 11 with native row 53, F(12)=762, and the field-coordinate sum 12+762 represents physical point 765, where F(765)=107. The independent polynomial implementations agree on all 160,680 ordered five-integer counterexamples, including the failure point and its evaluated value. The per-modulus checksums allow partial replay.

## Two compulsory native supports

Support 29 has 696 residual signed tables. Together with the 515 support-19 tables these give 358,440 possible pairs before testing intersections. The two underlying vector hosts have different prescribed native supports. When their common projective direction is nonshort, the two affine planes share the noncollinear triple consisting of the zero vector and both nonzero representatives of that direction. A noncollinear triple determines a unique plane, so this situation is impossible for the two distinct vector hosts. Among the listed pairs 36,661 have such an incompatible shared direction. In each presentation, the remaining pairs comprise 312,656 disjoint pairs and 9,123 that share one short direction.

For ordinary degree at most 256, the residual R above has degree at most 18. A disjoint pair prescribes R at 20 distinct points, so the coefficient of degree 19 in its interpolant must vanish. A shared-short pair prescribes 19 distinct values and determines R directly. In each surviving interpolation case, test the signed Steiner identity. In the 312 power-basis presentations, 97,503,997 disjoint pairs fail the degree test. All 44,675 remaining disjoint pairs and all 2,846,376 shared-short pairs yield a signed mismatch. There are zero polynomial candidates of ordinary degree at most 256. Hence a normalized geometric displacement in any of these presentations would require ordinary degree at least **258**.

## Coordinate families

The power-basis census uses every degree-seven generator in a fixed field, up to Frobenius and scaling. Scaling the identification by a nonzero scalar preserves ordinary degree. Applying the same Frobenius to inputs and outputs cubes each coefficient, again preserving ordinary degree. There are 2,184 possible generators outside the prime field and 2,186 nonzero scalings. The maps are distinct because the images of the first two catalogue basis vectors recover the scalar and generator. The power-basis result therefore applies to precisely 4,774,224 such identifications.

The normal-basis census takes the seven Frobenius conjugates of each normal generator and allows the same nonzero scalings. Normality is tested by the rank of the actual seven vectors. Exactly 1,456 elements are normal. Opposite generators yield identical normalized bases, and the seven Frobenius conjugates have identical degree obstructions. There are 104 signed Frobenius classes. The normalized coordinates divide every conjugate by the original generator, making the first coordinate represent the field unit. For these 104 classes the same two-host check eliminates 32,501,371 disjoint pairs by degree. All 14,853 remaining disjoint pairs and all 948,792 shared-short pairs violate the signed law. This gives another 1,591,408 linear field identifications with the same degree lower bound of 258.

The two families are disjoint. If a scaled sequence of normal conjugates were a scaled power basis, the first three entries would require u³/u=u⁹/u³. This requires u⁴=1. The multiplicative group has order 2,186, so its only elements of this type lie in the prime field and cannot be normal. The bound of 258 covers **6,365,632 distinct identifications**. The bound of 226 applies to every linear field identification.

## Reproduction

Decode the complete signed catalogues of supports 19 and 29 from the verified 59,984-row archive. Each TSV row starts with the one-based native ID and gives the 13 direction/total pairs in increasing direction order. The scalar-projection census uses a different codomain condition and is documented in FINITE-FIELD-INTERPOLATION.md.

```sh
python3 decode-native-59984.py native-59984-physical.json native-support-19.tsv --tsv-support 19
python3 decode-native-59984.py native-59984-physical.json native-support-29.tsv --tsv-support 29
node field-presentation-ranks.mjs --vector > bare-vector.tsv
node screen-host-interpolation.mjs native-support-19.tsv > one-host.bin
node screen-two-host-interpolation.mjs native-support-19.tsv native-support-29.tsv > power-profiles.tsv
node screen-two-host-interpolation.mjs native-support-19.tsv native-support-29.tsv --normal > normal-profiles.tsv
node screen-two-host-interpolation.mjs native-support-19.tsv native-support-29.tsv --normal --newton > normal-newton.tsv
cmp normal-profiles.tsv normal-newton.tsv
```

The independent C++ one-host routine computes barycentric weights, evaluates the 110-point base and the ten-point residual separately, then recomputes each physical discrepancy. The second JavaScript implementation uses Newton divided differences for each host contribution and a separate trace-based normal-generator enumeration. Its per-presentation counts and discrepancy histograms agree exactly on all 312 power and 104 normal classes. The independent C++ power-basis run also matches all 312 profiles byte-for-byte (SHA-256 `b93e3254fb3c0ee8c6c617f0240bf63ec9170b0af7ddfa09d74c92108edca3db`). Arbitrary higher-degree displacement functions remain within the scope of the outstanding geometric problem.

The complete one-host counterexample archive is `094cca76bcb17bd50d8033ee2f2478a9626dd0a9`. The 416-profile two-host receipt is `7447f33a9bc812a783a38dbeebae3ed976972066`. The independently decoded 59,984-model physical bank is `29404cd6ed5e1e34980068ddb9c6af26f12ac82e` in `../unique-native-gluing/forest-native/`, alongside its standalone decoder.
