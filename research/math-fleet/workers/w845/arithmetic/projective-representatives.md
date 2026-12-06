# Counting signed representatives of an odd projective quotient

For a power series F with integer coefficients and constant 1, separate its even and odd coefficients as F(x)=A(x²)+xB(x²). Write R=B/A. A finite statement through degree 2L−1 uses A and B through index L−1.

## Dense sign rows

Suppose every entry of A and B is ±1, and fix a nonconstant quotient R. Write r_j for its j-th coefficient and let l be the least positive index with r_l nonzero. Reduction modulo two gives R=1 mod 2, so all r_j for j>0 are even. The first nonzero one is ±2 by the coefficient equation at index l and A_0=1. Also r_0=±1.

For fixed coefficients of A before m, the equation at m+l contains r_0 A_(m+l)+r_l A_m plus a fixed even term. The four choices of A_m and A_(m+l) give four distinct consecutive odd values spaced by two, at most two of which are ±1. Partition consecutive lane sites into blocks of 2l, and pair the first l sites of each block with the next l sites. In the last partial block use all pairs that fit. Process left endpoints in increasing order. The preceding A sites required by each equation have already been chosen. With P=l floor(L/(2l))+max(0,(L mod 2l)−l) pairs, the number of raw representatives is at most 2^(L−P−1) after fixing A_0=1. The final division by two also follows by simultaneous sign reversal of A and B in the unnormalized count.

This bound is attained for every l by R=(1+z^l)/(1−z^l). Choose independent signs in the first l positions of each 2l-block, then negate them in the corresponding second l positions of A. The corresponding B repeats the first signs in the second half instead. A final partial block is treated in the same fashion. A constant R=±1 allows arbitrary A.

## The flat output flip code

Let p(n) be the coefficient of the unsigned partition series with weights 1 through 9, reduced modulo two. Write e_j=p(2j), o_j=p(2j+1). A flat output C has C_n=0 where p(n)=0, and C_n=±1 elsewhere. Let two such outputs have the same quotient R, and form the half-differences of their A and B lanes, reduced modulo two. Call the resulting binary series u and v. An entry of u or v records precisely whether the corresponding sign changed. Hence a fixed reference and u,v uniquely specify the second output. They satisfy v=(R mod 2)u, u supported on e and v supported on o. Normalization fixes u_0=0. The residue R mod 2 is independent of C because every allowed C has the same parity.

There is an elementary period T=10080 for p starting at index zero. In F_2[x], each 1+x^k, k≤9, divides (1+x^315) raised to 2^v2(k), because the odd part of k divides 315. The sum of these nine powers is 21. Their product therefore divides (1+x^315)^32=1+x^10080, and its reciprocal has a purely periodic expansion. The two lane support masks have period 5040.

To find the residue R, put Q=product over odd k≤9 of (1+x^k) in F_2[x]. Even factors cancel from the even-to-odd quotient. The identity 1/Q(x)=Q(x)/Q(x²) shows that R is the odd lane of Q divided by its even lane. Both share the factor 1+z+z³+z⁴. Dividing the even lane and the odd lane gives respectively

    U=1+z+z⁵+z⁶+z⁸,        V=1+z²+z³+z⁷+z⁸.

Thus all linear flip patterns are uniquely of the form u=UH, v=VH. The constant coefficient of U is one. For each m, the support conditions constrain h_m and the eight preceding bits. The accompanying exact program propagates all 256 states from zero, counting paths with arbitrary-precision integers. After one complete block there are exactly 2^161 paths and every path ends in state zero. The 19 successive zero-memory positions end at indices 5021 through 5039. Consequently the necessary linear code on any whole number of blocks is a direct sum of 161-dimensional block codes. For normalized coefficients the first block has one less free bit: the uncensored parity pair (e,o) itself belongs to the code and has u_0=1. Hence at fixed R the number of flat outputs through n full periods is at most 2^(161n−1).

For 66 lane sites, corresponding to unshifted degree 131, the finite code has dimension 7, yielding at most 64 normalized raw outputs. An independent restricted convolution matrix on the 30 A-lane sign positions has rank 23. A backward pass requiring eventual completion across the block identifies a four-dimensional projection onto the initial 66 sites. Thus for one fixed infinite R there are at most eight distinct normalized prefixes through 131. The first free h sites of the full block are 0,34,40,60,132. Any two normalized full flat outputs at the same R therefore agree through degree 67. These statements bound representative counts conditional on a common quotient. Each exact representative yields one of these linear flip patterns. The exact integer determinant supplies the additional verification.

## Solving an arbitrary odd product without a reference flat output

Given five actual signed odd rows with weights 1,3,5,7,9, multiply them to form Q and write it in even and odd lanes Q_e,Q_o. A flat C is compatible with an integer even multiplier exactly when Q_e B−Q_o A=0 to the target horizon. Indeed Q_e has constant one, so its inverse and the required multiplier are integral. The four actual even-row factors remain a further condition on that multiplier.

Write A=e−2u and B=o−2v with binary sign indicators supported on their respective lanes. The defect Q_o e−Q_e o is always even. Reducing its half modulo two gives affine right-hand sides for the linear system on u,v with homogeneous part (Q_e mod 2)v+(Q_o mod 2)u. This matrix depends only on the horizon: Q mod 2 is the unsigned five-odd-part series. The code deletes the normalized constant variable, precomputes row operations and a nullspace basis, tests consistency, enumerates the resulting affine coset, and checks every candidate by the original integer determinant. Thus it returns exactly the full set of flat outputs allowed by this univariate odd product.

The degree-131 matrix has 63 variables, rank 57 and nine independent consistency tests. On compatible right-hand sides the 64 modular candidates can each be checked exactly. The verified degree-131 stem produced exactly one raw flat output. A separate depth-first recursion on integer coefficients matched every individual result through odd horizons 1,3,5,7,9 for 34,962 possible five-odd-row inputs, and on 256 fixed random inputs at 131. This implementation addresses a supplied odd quotient. Global enumeration of the five odd rows and the full infinite nine-row problem remain open.
