# Single-list capacity of the Paley witness products

The alphabet is the twelve vertices of the Paley graph on 17 outside the fixed core `[0,1,3,7,8]`. Two alphabet symbols, including equal symbols, conflict if they lie in the same one of the ten old-edge witness sets. A set of words has list size one if every Cartesian product of witness sets meets it in at most one word. These statements concern that fixed witness family.

## Seven letters suffice

Take the five-cycle in cyclic order `9,6,10,12,4` and add two isolated symbols represented by `5` and `15`. Send the twelve original symbols to that seven-letter alphabet by the following fibers in the same order.

```
{9}, {6}, {10,14}, {12}, {4}, {2,5,16}, {11,13,15}
```

Every pair of equal or adjacent reduced symbols has its two fibers together in an old witness. The five cyclic edges use witness indices 9, 1, 3, 4, 6 respectively. The last two complete fibers are witness sets 2 and 7. On the seven representatives the conflicts are exactly the cycle edges and equality. Coordinatewise projection therefore preserves distinctness and nonconfusability on every code. The representative map sends each reduced code to an original code of the same size.

## The square

There are seventeen explicit words in the original alphabet. Five have both letters in the pentagon, using `(i,2i mod 5)` in its cyclic indexing. The independent pair of pentagon vertices `9,10` together with the isolated representatives supplies four words of each mixed orientation and four isolate-isolate words.

For the upper bound, the six original outsiders projecting to the cycle are covered twice by the five cyclic old witnesses. If each of these witnesses has at most K total multiplicity, their union on those six symbols has mass at most floor(5K/2). Each remaining group is itself a single witness. With a square cap of one, the cycle-cycle region contributes at most floor(5·floor(5/2)/2)=5. The four mixed regions contribute at most two each, and the four isolate regions contribute one each. Their sum is 17. The preceding formal rounded bound alone gave 18.

## Asymptotic constant for list size one

Let A_s be the greatest size of a code with list size one in s coordinates. For the seven-letter graph each choice of the j pentagon coordinates and the s−j isolate values supports a code of size at least 5^floor(j/2)·2^(j mod 2), by the two-letter pentagon code and its square above. Codes in all these parts can be united because different parts have nonconfusable letters somewhere. Summing gives A_s ≥ (2/√5)(2+√5)^s.

Lovász’s orthonormal representation of the pentagon has unit vectors u_i and a unit handle with squared overlap 1/√5. Add the two isolated symbols along two new mutually orthogonal unit axes, orthogonal also to the pentagon. Scale the pentagon handle by sqrt(√5/(2+√5)) and each new axis by 1/sqrt(2+√5). The resulting handle is a unit vector and has squared overlap 1/(2+√5) with every graph vertex. Tensor products belonging to distinct codewords are orthogonal, so Bessel’s inequality gives A_s ≤ (2+√5)^s. Taking roots proves the limit 2+√5 in this fixed-list model. The previously investigated linear list-size-s model has different constraints.

The source for the pentagon representation and the original zero-error capacity theorem is László Lovász, “On the Shannon capacity of a graph”, IEEE Transactions on Information Theory 25 (1979), 1–7. https://doi.org/10.1109/TIT.1979.1055985

The projected fibers, seventeen explicit valid words, and the universal seventeen-unit upper bound passed separate strict Lean 4.33.1 native runs. Seven declared axiom checks in the adjacent original stdout use only propext and Quot.sound; the closed witness and row enumeration are axiom-free. The all-dimensions consequence above is a mathematical derivation and has no analytic Lean acceptance receipt yet.
