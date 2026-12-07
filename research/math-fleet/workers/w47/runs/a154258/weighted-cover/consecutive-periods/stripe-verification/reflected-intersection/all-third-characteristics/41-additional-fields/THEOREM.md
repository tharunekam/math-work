# Five additional primes incompatible with 41 in a three-exception cover

For either parity, arbitrary forbidden residues, a finite regular background and an arbitrary third odd characteristic Q, the pair 41 and P cannot give a cover when P is any of 241, 271, 811, 2161 or 20641. Regularity refers to the normalized Fibonacci state order as defined in the neighboring five-characteristics paper. All digit counts below use the actual Fibonacci recurrences on the sixteen eligible even-even phases separately for each parity.

## The true-period-270 primes 271 and 811

For these primes the index step 12 has order 45. Their complete mixed-digit incidence table for a fixed phase and residue therefore has 81 ternary second-digit rows and 25 quinary first-digit columns. Each table entry is its unique pair of actual CRT index residues. For 271, the three most populated columns together have at most 9 hits on even inputs and 7 on odd inputs. For 811 the corresponding maxima are 6 and 5. In particular the union of any three columns eliminates at most 9/81 from absolute ternary measure. The actual ternary survivor mass is strictly greater than 2/9. Every such triple of quinary digits thus retains more than 1/9 ternary measure, which supplies at least two distinct *first* ternary digits. Each single quinary column alone has at most five hits in all cases.

Use the 64 binary phase labels with both free indices specified modulo two. Whenever the 41 mask removes at most three raw quinary digits, at least three quinary first digits remain with positive measure, since S5>1/5. Pick any three; the preceding three-column bound gives a common pair of surviving ternary first digits, and actual order-nine lifts of those digits, outside both fields. The full surviving binary mass on such labels exceeds max(1/32,m/1024) for every one of the 41·483 binary/input choices per parity, where m counts the good labels with a surviving low binary position. The respective minimum excesses are 9522176393424131 and 9752524079443203, in units of 2^−60. If 9 divides d(Q), choose only one of the three quinary digits; in that fiber the two named primes leave more than 1/9 ternary measure, above the established order-nine capacity.

For 25 dividing d(Q) use the binary labels where 41 removes at most two quinary digits. Their absolute surviving mass has minima 45550973412388099/2^60 and 45781321098407171/2^60, both positive. At most four of the 81 ternary residues have two or more quinary hits for P. Since more than 18 ternary digits survive, select a surviving one with at most one quinary hit. The union with the 41 mask removes at most three raw quinary digits, leaving more than 2/25 quinary measure, the required order-25 cap.

Handle 9 or 25 first. A remaining third order with both 3 and 5 then sees the rectangle on first digits and is excluded by reflected intersection. Odd support at least seven is excluded by the existing three-exception theorem. For the remaining orders 2^a·q, q=3 or 5 and a≥2, use the standard reflected binary argument. The 2×3 rectangle gives at most m/(32·2^(2a−5)) binary mass for a≥3. The above strong margin eliminates a≥5. For a≤4, all candidate high-subtype probabilities are at most 1/32 apart from 41 and 107. A repeated 41 is redundant and 107 is excluded by the established 41/107 theorem.

## Three quinary characteristics sharing finer binary digits

For P=241,2161,20641 the step-12 ordinary field order is 20 on the even phases and its squared sequence has period 10. Thus on each of the 128 labels with i fixed modulo four and j modulo two, both 41 and P remove only quinary first-digit masks. Enumerate their joint union. Certify that it leaves more than 2/25 quinary mass using either three or fewer raw deleted digits, or the verified mod-55 phase mass threshold after accounting for 5 and 11. Ternary survival is unrestricted by either mask. Consequently both a 2×3 rectangle and the order-nine and order-25 exclusions follow immediately, once this label has positive final binary mass.

Let m count good labels among these finer 128 after imposing all low binary residues. Each label has full binary weight 1/128. Within it, the number of image pairs used in the reflected argument for a≥3 is 2^(2a−6), half the old count because i has one additional fixed bit. At most two image pairs can be used, so the global bound is still m/(32·2^(2a−5)). Compare with max(1/32,m/1024) as before. The following table records all actual residues in the first two fields and at 3,7,23 before and after the mod-55 refinement.

| P | Parity | Initial combinations | Cases requiring the 55 lifts | Lifts requiring a last check |
| --- | --- | ---: | ---: | ---: |
| 241 | Even | 4772523 | 346 | 10 |
| 241 | Odd | 4772523 | 0 | 0 |
| 2161 | Even | 42794283 | 894 | 0 |
| 2161 | Odd | 42794283 | 866 | 0 |
| 20641 | Even | 408753723 | 304 | 0 |
| 20641 | Odd | 408753723 | 0 | 0 |

In the ten remaining tuples at P=241 there is still more than max(1/128,m/4096) of full binary mass on the good labels. The extended exact period census from the 41/181 proof through a=5 then leaves only possible third characteristics 241,2161,103681,41,107. A repeated prime gives the earlier two-exception theorem. The pair 41/2161 has already been proved here without any terminal obligations, and 41/107 is the older separate theorem. For 103681, iterate the exact 3×3 ternary first-digit table within each of the fine subtypes. No single forbidden residue hits more than two of its nine digits on any of the even-parity subtypes. Therefore whenever the 41/241 union leaves even one actual quinary digit, the strictly greater than 2/9 global ternary mass ensures a ternary choice avoiding 103681. The exact residual unsigned binary capacities certify all ten cases, with minimum positive margin 117608567450316035/2^60.

Programs `order45.mjs` and `fine-quinary.mjs` reproduce all figures using the accompanying absolute binary and mod-55 data. The binary estimates subtract absolute low-compatible capacity outside the chosen labels. Periodic lifting realizes the selected product coordinates at positive indices greater than one. The original pointwise A154258 theorem remains open.
