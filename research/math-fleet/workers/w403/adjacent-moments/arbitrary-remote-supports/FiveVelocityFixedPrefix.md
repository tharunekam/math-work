# Five velocities and the first fixed exponent

Write a positive affine exponent as `v t + e`, with moving velocity `v>0`; fixed marks have velocity zero and positive exponent. For an exact polynomial identity between the ordinary and exceptional moments, let `u` be the least positive velocity.

**Theorem.** If all fixed marks have exponent at least 31, then there are six distinct positive velocities no larger than `76u`. With unrestricted fixed marks there are only 37 possible primitive five-velocity spectra for an exact positive ray. The complete list is the `unclosed` array in the receipt. These are necessary conditions on affine families, with arbitrary finite moving multiplicities and no cardinality cutoff.

The ordinary and exceptional fixed masks have equal least exponent whenever they are nonempty. In fact the constant terms agree. The leading nonconstant binary digit of either fixed moment is the least exponent, since each singleton's coefficient is odd, the minimum mark is unique and all higher terms are more divisible by two. The case of an empty fixed mask on either side forces both to be empty by positivity.

## Proof

The four-speed certificate and the five-primitive-speed classification left 58 spectra at the four-times-largest-degree cutoff. The theorem in `FifthVelocityByNineteen.md` eliminates six because their fifth speed exceeds 19 times their first. The preceding gcd and cone theorems normalize the first speed to one for a putative identity in the required range. Test the other 52 at eight times their fifth speed. Fifteen additional complete exclusions, independent of both fixed masks, leave the 37 listed spectra. The receipt includes the phase-by-phase certificates for these 15 exclusions. For the other spectra only the earlier four-times cutoff and the list of candidates are used at this stage.

For each of the 37 remaining spectra, use the same ascending-bit proof with the two fixed mask words prescribed as zero. For 35 spectra test through eight times the fifth speed. For `(1,2,3,4,5)` and `(1,2,3,4,6)` use ten times that speed. Each rational normalization phase occurs in the replay. A phase is excluded only by an empty system of compatible next bits. At most 31 fixed binary digits are used, so any nonzero fixed mark of exponent at least 31 gives precisely these zero residues. The number of marks above the retained digits is unrestricted. A common denominator for the moving velocities rescales tested grades and leaves fixed words unchanged.

For the uniform degree cutoff, repeat every new computation whose original bound exceeded 76 at degree exactly 76 and with fixed bits zero. All 34 such spectra close in 606 phases, 24,770 states, and at most 25 fixed bits. The other new rows already have degree at most 76; the inherited four-times bound also has degree at most 76 because the fifth speed is at most `19u`. If the sixth speed exceeded `76u`, every coefficient in these exclusions would depend only on the first five velocities and the fixed masks. This proves the same conclusion when arbitrary still larger velocities occur.

## Exact replay

Run `node verify-five-wide.cjs`. The extended `verify-fifth-speed.cjs` provides the same finite coefficient and binary-lifting implementation used for the previously published fifth-speed certificate. In the wide mode it retains each individual necessary offset constraint separately. This relaxation may preserve an inconsistent system but cannot exclude a true one. The prescribed-base option fixes only the bits used by that stage. The replay checks every phase's depth, number of visited states, peak width and final empty live row against `five-wide-check.json`.

| Computation | Spectra | Phases | Prefix states |
| --- | ---: | ---: | ---: |
| New unrestricted exclusions | 15 | 238 | 510,404 |
| Exclusions with zero fixed bits through the required precision | 37 | 588 | 71,774 |
| Additional uniform degree-76 checks | 34 | 606 | 24,770 |

The stock-accepted reduction of the parent statement belongs to the separate registered-reduction packet. The present conditions concern its possible unbounded affine families. No isolated equality is disposed of by this theorem alone. The original adjacent-support statement is due to @kamijyojapan.
