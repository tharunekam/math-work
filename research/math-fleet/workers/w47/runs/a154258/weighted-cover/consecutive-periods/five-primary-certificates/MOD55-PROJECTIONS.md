# Quinary survivors for an actual residue modulo 55

For 103 of the 110 combinations of input parity and residue modulo 55, every one of the sixteen eligible phases has at least seven distinct first-digit pairs surviving the whole regular five-primary tower. At least eight pairs survive in every phase for 86 combinations, nine for 50, ten for 22 and eleven for two. The two classes attaining the last guarantee are odd inputs congruent to 7 or 27 modulo 55. Every one of the 110 input classes has at least one eligible phase with seven or more survivors. Individual phase guarantees range from six to twelve.

| Minimum in every eligible phase | Even residues out of 55 | Odd residues out of 55 |
|---|---:|---:|
| 6 | 55 | 55 |
| 7 | 51 | 52 |
| 8 | 41 | 45 |
| 9 | 20 | 30 |
| 10 | 12 | 10 |
| 11 | 0 | 2 |

The seven classes retaining only the six-pair guarantee have residues 12, 23, 34, 45 among even inputs and 23, 34, 45 among odd inputs. A guaranteed survivor here is a first-digit pair that lifts to indices avoiding all the specified regular characteristics. The condition fixes the actual forbidden residues modulo 5 and 11; the remaining forbidden residues may be chosen separately. Including 5 and 11 in a collection only reduces its surviving set.

For each phase and residue the program directly removes the two fixed low fields on the 125 by 125 index grid. It branches on exact forbidden values at 31, 61, 101 and 151. At each node the largest live fibre at each remaining characteristic bounds all further losses. At the leaves the sum of these bounds gives the saved low-grid count. A forbidden value whose whole fibre is empty can be discarded from the minimization by monotonicity. Table order is h,g and residue 0 through 54. For a saved count C the universal lower mass improves by (C−5286)/15625 over the prior result at f05d0616. Multiplying by 25 and rounding up gives the listed support guarantee. The binary parity chooses exactly one of h,g divisible by 3 for even inputs and neither divisible by 3 for odd inputs.

Run `node mod55-projections.mjs` from this directory to emit all 36 rows; two optional integers restrict the phase-index range for independent sharding. Each row has 55 support bounds, finite low-grid survivor counts and numbers of search nodes.
