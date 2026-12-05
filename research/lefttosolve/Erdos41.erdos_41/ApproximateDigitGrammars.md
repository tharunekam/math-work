# False positives in a grammar for a Sidon set

Let a nonempty finite acyclic circuit start with singletons of integers, and use binary union and Minkowski addition. Let its output be the finite set P of size M. Let A be any Sidon subset of P, of size m (unordered repeated pair sums are unique). Write g ≥ 1 for the number of gates, including leaves. There is an absolute constant C such that

    m ≤ C g^(1/3) M^(5/6).

Consequently, a circuit whose output contains a Sidon set occupying any fixed positive fraction of its values needs Ω(m^(1/2)) gates. The false positives can outnumber the true positives by any fixed factor. The result applies also to an arbitrary correctly accepted portion of a B₃ set, with no requirement that every true element be accepted. For an exact output the sharper |A|−1 bound on the number of union gates is proved in SumsetCircuits.md.

## Finding several neighbors for each accepted value

Fix an integer h ≥ 1. For each gate with value B select its h smallest elements, or all of B if it has fewer. These selections do not require that B be contained in the final output. Construct a single set D of positive differences as follows. At a union gate make a list of candidate values from the selections of both children. At an addition gate take all sums of one selected value from either child. For each candidate y add to D its positive differences from the selected elements of the parent gate. Leaves contribute nothing. There are at most 2h² candidates per gate and |D| ≤ 2gh³.

Every x in P except its first h smallest elements has at least h distinct neighbors x−d in P, with d in D. Start at the output with x=t+y, t=0, where the whole translate t+B is contained in P and y is outside the selection at that gate. At a union gate descend to a child containing y outside its selection if possible. At an addition gate choose a decomposition y=u+v; if u or v is outside the selection of its child, descend through that child, adding the other summand to t. Either descent preserves both conditions. A descent always moves to an earlier gate and can never end at a singleton. When descent stops, y is a candidate at the current gate. The gate has h distinct selected elements strictly below y, and translating them by t gives the asserted neighbors.

## Counting neighbors using pair-sum uniqueness

For each w in P put t_w = |{d in D : w+d lies in A}|. Any two distinct differences d,e can occur together at at most one w. If they occurred also at w'≠w, the four accepted values would give the two different equal-sum pairs of an additive rectangle. This remains true when its two middle values coincide. Thus the sum of t_w(t_w−1) over P is at most |D|(|D|−1). Since t ≤ 1+sqrt(t(t−1)) for every nonnegative integer t, Cauchy–Schwarz gives

    h(m−h) ≤ Σ t_w ≤ M + |D| sqrt(M) ≤ M + 2gh³ sqrt(M).

For an explicit consequence, take h = ceil(4M/m), with m ≥ 1. Then 4M/m ≤ h ≤ 5M/m. If h > m/2 then m² < 10M and the desired bound follows already. Otherwise the left side is at least hm/2, while M ≤ hm/4, so m ≤ 8gh² sqrt(M) ≤ 200g M^(5/2)/m². Combining the cases gives the displayed bound with C=6.

## Application to error-tolerant digit descriptions

A binary context-free grammar with R binary and T terminal productions on length d digits produces a circuit with O(R d³+T d) total gates. Each productive split uses one sum gate, each terminal alternative a singleton and each nonempty union averages fewer than one binary union per alternative. Empty alternatives may be discarded. Weighting by the digit positions makes every output value the encoded integer. This construction works for a grammar chosen separately at each height.

If the accepted values include m ≥ c N^(1/3) members of a B₃ set at digit length d=O(log N), and contain at most K m total values, then R+T is Ω_{c,K}(N^(1/6)/(1+log N)³). For a fixed grammar, the fraction of true positives among accepted values is at most O(g^(2/5)/m^(1/5)); in the cubic regime this is O((log N)^(6/5)/N^(1/15)). All bounds are finite and unconditional. There is no restriction on the algorithmic description of the sets quantified over by the original Erdős question.
