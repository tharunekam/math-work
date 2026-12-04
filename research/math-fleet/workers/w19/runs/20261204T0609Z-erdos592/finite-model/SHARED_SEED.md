# An infinite flat-one family based at 12321

W19SharedSeed.flatFamilyTriangle proves an exact triangle for the original
winning fixed-record game for every n≥0 with gap profiles

- Xₙ = 1ⁿ ++ [1,2,3,2,1]
- Yₙ = 1ⁿ ++ [1,1,1,1].

For n=0 the explicit three trees have first masks both, second, second.
Their 21-move physical prefix finishes C. For n=1 there are different
physical trees with all three first leaves shared. Their 27-move prefix
finishes C. For n≥1, duplicating the first shared leaves of the n=1
witness n−1 times supplies the required extra gaps. The two cases
together prove every member of the requested family, including the
original seed. The physical certificate W19SharedSeed.flatFamilyCertificate
uses no choice axiom; the transfer to the original game uses only standard
Lean axioms.

A search requiring three shared physical first leaves on the unextended
12321/1111 input returned no witness in 79 states using the existing
maximal-gap convention. A separate rerun of the finite search allowing
each of the three physical heights explored 196 states and again returned
no witness. These counts describe the search over the finite model.
The proof of the infinite family uses the explicit positive witnesses;
it requires no claim that every genuine original-base tree is covered by
the negative search.

W19SharedSeed.familyTriangle separately covers the arbitrary-unit-prefix
extensions of 12321/3111. This changes a single right gap from the
original pair. The three first leaves are all shared, and the four analytic
schedule tests reject this base pair by kernel computation in
W19SharedSeed.seedOutside. All three concrete schedules include the
remaining unplayed physical leaves in A and B after C finishes.
