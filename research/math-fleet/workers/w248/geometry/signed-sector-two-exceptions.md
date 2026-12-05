# Sharp two-per-parent transport with two exceptional parents in every signed sector

Let w be any fixed geodesic word of length l in the original signed S,T marking of SL₂(Z/n), n≥2. Its radius-d sector consists of elements with some shortest spelling beginning with that entire word. At d≥l+3 there is a single assignment of every sector child to a right one-step predecessor in the preceding w-sector. Each parent has capacity two except for at most two named parents, each of capacity three. They are

    (product of w) T^(d−1−l)  and  (product of w) T^(−(d−1−l)).

In particular every subset X of the sector has |X|≤2|N_right(X)|+2, where N_right uses all genuine signed right-generator predecessors in the same sector. The stronger inequality counts on its right only those named parents which occur in the neighborhood, once each. It also holds with the ordinary preserving-prefix geodesic ancestors from the chosen assignment alone.

For a single initial letter a this gives the bound at d≥4. Equivalently the entire strict side of an oriented signed edge, at any level and for either translation or rotation, admits the same additive-two subset comparison from radius j≥3 to j−1. Indeed translate the child by the inverse designated letter to remove the initial letter. This preserves right adjacency. Reversing the designation realizes either orientation of the strict edge. The result controls the possible overload even at the early odd central cutoffs where a three-to-one subset really occurs. The whole sector itself obeys the zero-error signed two-child and Fibonacci bounds in f3150b5e and 817830f5, respectively.

## Signed canonical suffixes

Select for each child the colexicographically first geodesic beginning with w. Read words from the right and put both rotations before both translations, with S preferred to S⁻¹. Break the translation tie in a fixed order. The remaining suffix after w is called the residual word. Removing the final letter preserves canonicality in the preceding sector: replacing the prefix by a better spelling changes the first differing letter in the same direction after appending that letter. Actual right children are therefore counted by their possible canonical continuations. The residual word of a parent has length d−1−l≥2. Unlimited use of w as a tie-break or braid site is unnecessary; all changes below occur after w.

1. When the residual word ends in a translation, only the same translation can continue it geodesically. If that word has an earlier rotation, the nonpreferred rotation cannot be appended canonically either. Flip the earlier rotation sign and the appended rotation sign simultaneously. The two introduced central minus signs cancel exactly in SL₂(Z/n), and the resulting shortest spelling ends in the preferred rotation. Thus at most two children remain. Without an earlier rotation the residual is pure: all its translations have the same sign by geodesicity. This gives exactly the two stated possible exceptional parents, with at most three children each.
2. When the residual word ends in a rotation preceded by a translation tᵋ, at most one rotation can follow because the inverse would cancel. At most one translation can follow canonically: appending tᵋ to that last signed rotation and its preceding tᵋ gives a three-letter suffix with a same-length alternative ending in a rotation. Indeed tᵋ s tᵋ=s t⁻ᵋ s in the projective modular group. Choose either rotation sign in the signed replacement and then choose the other to give the required central sign. The replacement has the prescribed original signed product, and its last letter has higher colex priority. Thus at most two children remain.
3. When the last two residual letters are rotations, any further rotation makes a three-rotation suffix reducible to a single rotation by S⁴=I. Only the two translations could extend it. In fact neither is canonical, since the existing double rotation is central and can be moved past that translation, producing a preferred last letter.

These cases exhaust all signed geodesic spellings in the registered alphabet and survive at every quotient level. Distinct signed letters coinciding at small levels can only reduce the number of distinct physical children.

## Both exceptional slots are necessary simultaneously

Use the original level n=51 and the strict rotation sector defined by |x|=j and |S⁻¹x|=j+1. At j=23 select the six actual matrices

    T^23, T^22 S, T^22 S⁻¹, T^(−23), T^(−22) S, T^(−22) S⁻¹.

Each belongs to that strict sector. Their complete union of eligible parents at radius 22 is precisely {T^22,T^(−22)}. This remains the full union after adding all near-left marked steps and all far-left conjugate steps S j S⁻¹ to the right steps. Thus 6=2·2+2 forces the additive constant to be at least two and both overloads can be necessary at once. The first three points were the earlier odd-sector obstruction; the negative-translation companions verify simultaneous overload. The companion executable constructs every determinant-one matrix of the physical group, performs BFS on all four original generators, verifies both distances for all six children, and filters all one-step candidates by the two actual parent distances. The stored output lists each matrix.

This subset estimate has a different conclusion from unimodality of the unrestricted original spheres. It gives the locations and exact total size of all possible extra child loads in this marked-direction comparison.
