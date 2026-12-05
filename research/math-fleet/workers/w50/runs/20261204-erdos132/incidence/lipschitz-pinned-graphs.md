# Nonarchimedean contraction on the graph of a function

This conventional proof gives a linear bound for a family of actual Euclidean sets in the Erdős 132 problem. The parity of the Gram determinant is unrestricted.

Let p be an odd prime, T⊂Q finite, f:T→Q arbitrary and D a positive rational. Assume an integer m satisfies v_p((f(x)−f(y))/(x−y))≥m for every distinct pair with nonzero vertical difference, and v_p(D)+2m>0. Then in A={(x,√D f(x)):x∈T}, every site has at most two neighbors at any realized positive distance. Consequently every realized distance has at most |A| unordered incidences, is rare, and |A|−1≤2|rareDistances A|.

Multiplying f by p^(−m) and D by p^(2m) allows one to assume that f is p-adically 1-Lipschitz and v_p(D)>0. This leaves all ordinary squared distances identical. Let a be a pinned horizontal coordinate. For a neighbor b≠a, put B=b−a and h_b=(f(b)−f(a))/B. Its squared radius is B²(1+D h_b²), with the second factor a p-adic unit. All neighbors of a fixed positive radius thus have the same p-adic horizontal size s=|B|_p>0.

Take two such neighbors b,c with b≠c, and let C=c−a. Subtracting the equal squared radii and dividing by b−c yields

    B+C = −D · [(f(b)−f(c))/(b−c)] · [(f(b)−f(a))+(f(c)−f(a))].

The first bracket has p-adic size at most 1 and the second has size at most s. As |D|_p<1, necessarily |B+C|_p<s. Suppose a third neighbor e gave E=e−a. The same estimate applies to B+E and C+E. The ultrametric inequality applied to 2B=(B+C)+(B+E)−(C+E) now gives |2B|_p<s. Odd p gives |2B|_p=|B|_p=s, a contradiction. Counting from any site proves the asserted bound.

Every integer polynomial f sampled at finitely many integer x is p-adically 1-Lipschitz, since x−y divides f(x)−f(y). Thus the conclusion holds for (x,√p f(x)), also for p=3 and the Eisenstein field, and for (x,p f(x)) in the ordinary rational plane with squared coefficient p². More generally only the secant slopes at the chosen sites enter. Similarities of the complete configuration preserve distance incidence counts.

For example, the three occupied sites with horizontal coordinates −1,0,1 and vertical coordinates proportional to x² give the middle site two neighbors at equal radius. The bound of two per pinned circle is attained. The proof above is separate from the common-parity ramified Gram theorem, which applies to configurations described intrinsically by squared-distance labels.
