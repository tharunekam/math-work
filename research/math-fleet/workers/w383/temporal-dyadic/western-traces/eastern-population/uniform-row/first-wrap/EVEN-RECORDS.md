# Filtering first-wrap equality after an even record

Write b_j(t) for the right-front singleton columns. Suppose the columns through e−1 share period P, e=2i is an even record, and b_e(t+P) is the complement of b_e(t). Set W=b_(e−1), F=b_(e+1), and D(t)=F(t+P) XOR F(t). The Rule 30 recurrence gives the exact identity

    D(t+1) = D(t) XOR NOT W(t).

Indeed the two copies of the driver are (b_e(t) OR W(t)) and ((NOT b_e(t)) OR W(t)); they disagree exactly when W(t) is white. As a result D(t) is D(0) XOR the parity of the number of white observations W(0),…,W(t−1).

If W has an odd number of white observations in a full period P, D(t+P) is its complement and F(t+2P) is the complement of F(t). Every prior surviving phase has four lifts modulo 4P, exactly two of which pass the new odd-column test; this is the odd-record case. If that white count is even, D is P-periodic and F is 2P-periodic.

In the even-count case, let S be the set of old phase classes modulo P passing all tests before i. Partition S by the parity of the number of white ticks of W before time m+i. Write a,b for its two part sizes. For each m with D(m+i)=1 the two lifts modulo 2P give opposite F bits. At least min(a,b) old phases therefore lose one lift. The relative fraction left by this stage is at most 1−min(a,b)/(2|S|). The exact bound uses the class with D(0) XOR parity equal to 1. The two lifts of each unsplit phase can still both be removed if their common bit is black.

The new criterion applies even if odd records eventually cease. If the sum of min(a,b)/|S| over those even-record stages diverges, the product of the displayed relative bounds is zero, so first-wrap agreements have upper natural density zero. Take a finite sequence of stages first: outside the finite initial range m≤max i, every actual agreement passes them, and all intermediate tests can only decrease its density. Then pass to the limit. This criterion does not currently establish divergence for the singleton.

The supplied executable uses the independently replayed 129 first-witness rows from long-screen.json. For e=64 the old eight phases split 5:3 in white-count parity. The measured D(0)=0 forces three losses, and exactly 13 of 16 lifts survive. For e=66 the 13 old phases split 7:6. Six losses are forced by rank parity and another six lifts have the common black bit, leaving 14 of 26. The finite counts and the result for the full 70-column screen use compatible periods and time origins.

The three proof declarations in EvenRecord.lean express the one-tick recurrence, prefix-parity identity, and doubling consequence. Their source awaits the pinned kernel. The main center density is open.
