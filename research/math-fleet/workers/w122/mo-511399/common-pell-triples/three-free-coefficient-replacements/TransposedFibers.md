# Iterating transposition on the 413 two-input search models

Starting with the 412 fixed models and the additional model (10,791,64081) in TwoAnchorFibers.md, take every triple of distinct positive inputs of each model as a new increasing coefficient triple. Compute its complete set of positive inputs. Repeat with each newly reached triple. This process reaches exactly 631 coefficient triples. All 631 positive fibers are complete, and no further triple appears after the second generation.

| Generation | New coefficient triples |
|---|---:|
| First | 583 |
| Second | 48 |
| Third | 0 |

| Number of distinct positive inputs | Reached triples |
|---:|---:|
| 0 | 341 |
| 1 | 191 |
| 2 | 41 |
| 3 | 36 |
| 4 | 16 |
| 5 | 6 |

There are 475 positive input–ordinate pairs across 1,452 admissible square classes. The six five-input triples are (1,5,26), (1,10,1407), (1,11,316075), (1,24,97), (1,55,276), and (5,24,3749). Every ordinate is recomputed in positive integers, and the original complete fixed-fiber solver supplies the proof that each list is exhaustive.

For each parent the three new coefficients are its chosen inputs. The parent's coefficients can supply candidate inputs for the child; membership requires its own square-product check. The operation acts on positive integral models in their given scaling. Keeping this scaling also retains nonprimitive charts whenever they occur.

The enumeration uses no cutoff on coefficient size, height, or number of iterations. Every positive input in every returned list is used. Among the first-generation triples were six with largest coefficient 564,932,600,111, all of which have empty positive fibers. At the end of generation two each outgoing triple already belongs to the visited set. Induction then proves termination and exhaustiveness. The 631 counts refer to the models reached after at least one operation; a starting model that is reached can count in that set.

Run `node verify-transposed-fibers.mjs` to reproduce every complete fixed-fiber certificate, each exact ordinate, both generations, and the terminal equality. This operation closes the stated 413-seed set. Earlier finite transposition searches can share individual models.
