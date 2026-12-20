# Rank-40 singleton first-wrap screen

**Circumference 8 is the only positive first-wrap agreement through 405,853,437,959.** Three distinct actual agreements must span at least **34,359,738,368** circumferences, four at least **68,719,476,736**, and any interval of one trillion consecutive circumferences contains at most **17**. The upper Banach density is at most **25/2^49** using the indicated published later dyadic records. These bounds concern the actual one-black-cell Rule 30 ring/line comparison at the first wrap. They leave the registered center-column frequency open.

## Exact orbit computation

The 84-bit physical right front returns to its initial state after T=2^36 updates. During one T-block the drive for sites 84 through 91 therefore repeats. For each of the five listed starting values of bits 84 through 87, the program integrates these four bits and the full permutation of the 16 possible starting values of bits 88 through 91. A four-bit output at index j is its own input bit XOR a Boolean function of the j lower input bits. These four functions are stored as 1+2+4+8=15 truth-table bits. Composition is evaluated in chronological order. A saved partial-block map gives the state at an arbitrary stipulated offset within T.

The 16 successive eight-bit suffixes at the T-block boundaries, followed by the closing suffix, are:

    0, 9, 236, 29, 64, 73, 172, 221, 128, 137, 108, 157, 192, 201, 44, 93, 0.

They give an exact 92-site orbit of period 16T=1,099,511,627,776. A physical difference at site 91 after 2^39 updates proves the period does not divide 2^39. The last record at rank 40 lies beyond these 92 sites; the finite screen at this step tests the 46 odd sites 1 through 91. This computation composes one exact 2^36-tick block. It does not require traversing a trillion steps one by one.

| Rank | First differing site within 0…91 | Tested odd sites | Remaining half-size residues |
|---:|---:|---:|---:|
| 37 | 86 | 43 | 15 |
| 38 | 90 | 45 | 14 |
| 39 | 91 | 45 | 28 |
| 40 | All return | 46 | 28 |

The complete 28-element list is in rank40-independent.json. A separate replayer decodes each local permutation into its 16 scalar images, assembles a 92-element Boolean row, and applies scalar Rule 30 to every test. It reproduces all four finite residue sets. It also agrees bit-for-bit at all **25** common physical samples of the earlier complete 88-site rank-37 sweep and all **45** common samples of the 160-site direct positive-time evolution through 2^37. The latter used a different transfer construction.

## True positive circumferences and signed observations

Of the rank-40 list, the half-sizes strictly between 4 and 202,926,718,980 have first failing odd indices as follows. Here j tests physical site 2j+1 at time m+j.

| m | j |
|---:|---:|
| 30,643,585,028 | 47 |
| 68,719,476,740 | 47 |
| 120,259,084,288 | 46 |
| 120,259,084,292 | 46 |
| 137,438,953,476 | 48 |

The last state is obtained by four literal ticks from the 160-site endpoint at 2^37. The next unresolved half-size yields the stated finite horizon. The initial singleton startup checks both n=0 and n=8; each agreement has black sign +1. For every 9≤N≤405,853,437,960, the sum of the signed line partial sum and the signed ring-diagonal partial sum through n<N is consequently exactly 4.

At rank 40 the next published record is site 93. Its gate leaves at most one child per old residue. The 160-site fronts show that the rank-40 candidates 30,643,585,028 and 68,719,476,740 pass site 93 but fail site 95; 137,438,953,476 passes site 93 but fails site 97. Those sites lie before the next record at 100 and so these are three separate full rank-41 exclusions. This leaves at most 25 rank-41 half-size residues. Published odd records at ranks 42, 46, 49, 53, 55, 56 and 57 give the upper half-size density 25/2^48, or **25/2^49** among all circumferences. The old positive startup exception m=4 passes every odd coordinate used here in the directly recorded 160-site front.

In the exact sparse hypothesis from the proposed H2 reduction this proves each positive test multiplier k≤22,517,998,136,852. There is a periodic gate of period Q=2^59 and at most B=25,600 admitted circumferences; choose N₀=ceil(k(B+2)Q/(Q−kB)). At least 95.55% in lower Banach density of the starting positions of a trillion-bit window give exact complementary signed line and ring words throughout that window. This follows by a union bound over translates of the periodic gate. The universal multiplier assertion and the ring's own balance are separate open estimates.

## Spans and progressions

Sorting the 28 necessary residues cyclically, the smallest span of k points is obtained by k consecutive entries of the sorted periodic list. Each comparison below is for actual circumferences, twice the half-size span.

| Number of distinct agreements | Required span |
|---:|---:|
| 3 | 34,359,738,368 |
| 4 | 68,719,476,736 |
| 5 | 171,798,691,848 |
| 6 | 240,518,168,584 |
| 8 | 309,237,645,320 |
| 9 | 418,780,282,880 |
| 12 | 679,762,460,672 |

The 28 residues realize 333 distinct differences modulo 2^40. Checking the progressions in this finite cyclic list forces the half-size spacing to be divisible by 2^34 for three terms, by 2^37 for four terms, and by 2^40 for five or more. If the spacing has 2-adic valuation v, the positions 2^(r−v) steps apart cannot both pass an odd record at rank r≥v. Thus an odd record with 2^(r−v)<k excludes valuation v for a k-term progression. Together with the finite list and the published records, **five-term agreements have circumference spacing divisible by 2^44 and nine-term agreements have circumference spacing divisible by 2^59**. The complete span and initial valuation tables appear in rank40-geometry.json.

## Reproduction

The group-map source is the exact file from worker commit 999c24c1ec466e6089c0fa45b0bebcab4ea32218, Git blob 6d8f7a8bed4c45667aa71997351d340fe1d18679. The final partial-map archive at 44f2d3cd5ddd642de0324ed697f8a4aa035a7d82 is Git blob 2d68e90b4ddfb9e0dc698a538682cccdf1723850. The independent scalar checker was committed before the final map at 65ff49a9c23d9243fe90e5d7e6cfe034c7e61a4e. The entire positive 160-site physical archive through 2^37 is Git blob c64abd41740740aa19bb87aa12fe1df84211a570 at 99da7967776d1b3f5d140258ff1a781aa730319a. The shorter 88-site input is Git blob 8f0a6970460af8011eca913f739eb971ab361319 at eee4dd9fa86c34111b12a2a9e125bddeff5c8af8.

```
node check-period-map-r40.js period-map-r40-final.json rank37-forward-input.json positive160-2p37.json
node aggregate-periodic-gates.js rank40-independent.json positive160-2p37.json
node rank40-geometry.js rank40-independent.json
```

For the fixed finite record values beyond the computed 92 physical sites, see the attributed sources in RANK-37.md and AGREEMENT-PROGRESSIONS.md. The latest native Lean status of the proposed canonical reduction is tracked separately. These are reproducible finite-orbit and combinatorial proofs.

## Complete comparison of the two positive-time evolutions

The 160-site eight-tick simulation and the independent 100-site four-tick simulation agree at every one of the 143 times saved in the wide run. The four-tick archive includes 125 event rows and three twelve-bit tiles at each of the remaining 18 checkpoint times. Those times are multiples of 2^32, where the 64-site prefix returns to the singleton. Reconstructing all 100 cells from those tiles and applying the physical recurrence also gives the same first failed gate at every sample. Four steps beyond the common 2^37 endpoint, both rows first fail at test j=48 (physical bit 97 in its delayed row).

```
node compare-complete-positive.js positive160-2p37.json cone100-2p37.json positive-checkpoint-tiles.json
```

The checkpoint receipt lists the immutable Git blob for each of the 18 additional rows from independent source commit 0b9615035cc48a695a1003104567869b50ce3fc3.
