# Penultimate pairs in a diameter double star

Earlier W50 results in `../diameter-gap-star/diameter-cover-pendant-bounds.md` already give the pendant-excess-three consequence. The sharper general theorem `../diameter-gap-star/all-joined-double-stars-six-diameters.md` proves e_L+d≤n+6 for every joined double star with d diameter edges. The argument below records a direct check that retains the two penultimate spoke counts.

Let the diameter graph on its active vertices be a tree with a central diameter op and at least one pendant neighbor at each of o,p. Put B=A minus {o,p}. Write b_o,b_p for their numbers of pendant diameter neighbors, and k_o,k_p for their numbers of penultimate neighbors. For a real t put t₊=max(t,0). Then

    e_L ≤ n−2 + min(k_o,2)+min(k_p,2) − (b_o−2)₊−(b_p−2)₊ + 1[k_o≥3 and k_p≥3].

In particular e_L≤n+3−(b_o−2)₊−(b_p−2)₊. If the total pendant excess (b_o−2)₊+(b_p−2)₊ is at least three, the two largest distances are both rare. This applies at every diameter ratio.

Every distance inside B is at most L. Seen from o, all B sites lie in the open half-plane in the direction p−o: the inequality |z−p|²≤D² implies 2(z−o)·(p−o)≥|z−o|²>0. The same holds at p. Among the B-spokes at each center of length L, and separately of length D, take those strictly between the two angular extremes. Call the resulting two collections of pins I_o and I_p. Each pin in their union has no L-neighbor in B. In fact for every y in B the strict semicircle comparison makes this pin closer to y than at least one of the two outer spokes, which are themselves sites in B. This is the same strict upper-semicircle lemma as in the diameter-star theorem.

There is no pin at distance D from both centers since the diameter graph is a tree. A pin x with |x−o|=D and |x−p|=L cannot be in I_o. Every other D-spoke y from o in B has |y−p|≤L: equality D would produce a diameter triangle. With angular origin the ray op, the value |y−p| increases strictly with the absolute angular deviation of that spoke on the forward semicircle. Thus x is an angular extreme, including the possibility that the opposite extreme has the same absolute angle. The symmetric mixed-spoke case cannot be in I_p.

An intersection pin of I_o and I_p must therefore be at distance L from both centers. The two possible common L-neighbors, if distinct, have separation √(4L²−D²). Pendant neighbors on opposite sides of the graph give an induced diameter P4 and hence D≤φL<√3 L by the golden path lemma. The separation of two common L-neighbors would exceed L, impossible within B. So there is at most one intersection pin, and even one requires k_o,k_p≥3.

The L-edges inside B have at most |B|−|I_o∪I_p| members by Hopf–Pannwitz on their active vertices. This also holds when there are none. The k_o+k_p remaining L-pairs join a center to B; the pair op is a diameter. Inclusion-exclusion and the intersection bound give the stated inequality. The diameter itself occurs at most n times.
