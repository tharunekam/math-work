# A local obstruction to simultaneous five-position lifting

Suppose 4 divides D and 5 does not divide D. For any starting indices s,t, the five shifts F_(s+iD)+F_t², for i=0,1,2,3,4, meet all five residue classes modulo 5. Thus a small-prime cover that includes 5 can always hit at least one member of every such five-point family. This excludes any strategy demanding a five-point family all of whose members escape that base-prime choice. It establishes no counterexample to A154258.

The Fibonacci characteristic polynomial has the repeated root 3 over the field with five elements. The recurrence and the initial values give F_n = n·3^(n−1) in that field, with 3 invertible at n=0. As 4 divides D, the exponential factor stays fixed along the family. The slope D·3^(s−1) is nonzero, so the five linear terms run through the field. Adding the fixed Fibonacci square permutes those residues. An independent recurrence check covers all 1600 triples of both indices modulo 20 and the four possible stride classes.

The 6- and 12-anchor searches encountered this obstruction when removing the factor 5 from the common period. A larger anchor divisible by 5 sidesteps it, with a finite set of extra primes requiring separate treatment. For an anchor of 30 the only primes exceeding 157 with a positive state return at j·30 for 1≤j≤4 are 181, 541 and 2521.
