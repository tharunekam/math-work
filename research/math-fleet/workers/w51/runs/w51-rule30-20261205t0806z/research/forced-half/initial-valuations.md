# Exact arithmetic boundary-run lengths

Under a white wall let the initial finite western row have integer encoding n. The first even iterate of F(n) = (n >> 1) XOR (n OR 2n) occurs exactly at age v₂(3n+1). Under a constant black wall the first black boundary observation, and hence the first R2.H1 witness, occurs exactly at age v₂(3n+2).

The initial comparison rays have alternating bits and respective 2-adic values −1/3 and −2/3. Stripping the lowest binary digit interchanges the two residues after division by two. Having d matching digits is precisely divisibility of 3n+1 or 3n+2 by 2^d. The western input permutes the output of Rule 30, so the initial index of first disagreement is exactly its first arrival time at the wall.

The integer audit checked 524,288 ordinary seed/wall combinations and 1,024 extremizers with exact first changes through age 1,024. The source proves the divisibility and first-change statements for all n and d, pending the stock kernel. It gives the contiguous-run law; the general stride-p arithmetic progression assertion remains open.
