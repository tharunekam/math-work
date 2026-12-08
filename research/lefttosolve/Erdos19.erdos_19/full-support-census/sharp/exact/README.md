# Exact chromatic indices of all 19,748 geometric models

This directory refines the twelve-color theorem to an exact answer at every row of the full-support census. There are 285 models with chromatic index 10, 19,461 with index 11, and two with index 12. The hypotheses here are the wider geometric hypotheses documented in the parent directory. The twelve-color upper bound also eliminates the auxiliary NoMAF obstruction in the registered H4 problem.

The earlier all-model archive supplies the eleven- and twelve-color witnesses. The added 285 ten-color witnesses use the same hexadecimal digit format and ascending line-mask order. The verifier rebuilds every completion and checks that colors are disjoint. Exactly 19,420 models have a point incident with eleven lines, and the other 328 have maximum point degree ten. Those stars provide direct lower bounds. Two cases have the earlier odd-transversal proof excluding eleven colors.

There are 43 additional obstructions to ten colors. For 42 models, the JSON specifies an eleven-point set S. A color class consists of disjoint lines, so its sum of floor(|line ∩ S| / 2) is at most five. The corresponding sum over all lines is 51 for 39 models and 53 for three models. Ten classes can contribute at most 50.

The remaining obstruction is the six-line subfamily of a Fano plane on seven points A, together with a disjoint four-line Pasch configuration on six points B. All 42 cross pairs are ordinary lines. Within A the three ordinary lines are precisely the sides of the deleted Fano triple. Within B the three ordinary lines form a perfect matching. There are 48 ordinary lines in total.

The same rounding principle resolves this geometry using divisor three. Give each A point weight two and each B point weight one. A color class has total rounded line weight at most floor(20/3)=6, where the rounded line weight is floor(sum of its point weights/3). The 42 cross pairs have weight one each, the three ordinary A pairs have weight one each, the B pairs have weight zero, the six Fano triples have weight two each, and the four Pasch triples have weight one each. The total is 61. Ten disjoint color classes could supply at most 60.

A second proof counts ordinary matching positions. In a ten-coloring all six B points have degree ten and must see every color. Each color class can contain at most one Fano triple and at most one Pasch triple because the triples in either group intersect pairwise. A class containing both types accommodates at most three ordinary lines. The three B points outside its Pasch triple must use cross pairs, as each Pasch triple occupies one end of each ordinary B edge. At most one unoccupied A point then remains. A class containing a Fano triple alone accommodates at most five ordinary lines since it has only ten unoccupied points. A class containing a Pasch triple alone accommodates at most four ordinary lines. It needs three cross pairs, and the remaining ordinary A edges lie in a triangle, whose matching number is one. A class containing neither type accommodates at most six ordinary lines. If t classes have both types, the four class counts are t, 6−t, 4−t and t. Their combined capacity is 3t+5(6−t)+4(4−t)+6t=46. The independent finite matching dynamic program in capacity.py obtains the same bound directly from the literal masks.

The last positive ten-color witness has the entire seven-line Fano plane on A and the four-line Pasch configuration on B. After assigning the seven colors used by the Fano triples and distributing the Pasch triples, the eighteen uncolored cross pairs form a bipartite graph of maximum degree three. It admits the three explicit matching colors in the archive. The verifier checks the literal assignment without a graph-coloring oracle.

Run the verification from this directory with:

```sh
python3 check.py ../sharp-colorings.tsv.gz
```

This verifies all 1,099,828 assigned lines and every lower bound. The original complete census and its independent enumeration are in the parent research package.
