# Exact last-congruence distances and first ball separation at 2048

Let P_m=SL₂(ℤ/m)/{±I}. The kernel of the twofold change of level P_2048→P_1024 consists of the eight classes with unique representative in the signed congruence kernel
    
    K(u,v,w)=I+1024 [[u,v],[w,u]],    u,v,w∈{0,1}.

The determinant expansion gives trace zero in F₂; no other restriction is needed, and the two sign choices have different reduction modulo 1024. For any one K≠I the minimum R for which there exist X,Y∈B_R(P_2048) with X⁻¹Y=[K] equals ceil(|[K]|/2): a shortest spelling splits into two pieces, while any pair immediately gives the reverse bound. The true signed/projective mod-2 parity homomorphism sends both T and S to the nontrivial value, and sends K to zero, so |[K]| is even. Therefore |[K]|=2R exactly. In the signed group the same lengths hold. A nonpure projective target has a shortest spelling with a rotation, whose sign can be switched by replacing S with S⁻¹. The only nonidentity pure case here is T^1024 and its shortest length below 1024 forces a rotation too.

The computed signed distances are

|u|v|w|Distance|
|---:|---:|---:|---:|
|0|0|0|0|
|0|0|1|54|
|0|1|0|54|
|0|1|1|50|
|1|0|0|52|
|1|0|1|50|
|1|1|0|50|
|1|1|1|54|

Thus the genuine antipodal parabolic T^1024 and its negative both have length 54. The nontrivial mixed scalar 1025I and its negative have length 52. Conjugate kernel elements can have different midpoint multiplicities, although the seven lengths happen to respect the three nonzero conjugacy orbits of this particular last kernel.

**First ball changes.** All 635,616 integral projective points through radius 24 inject downstairs and upstairs. At radius 25 all 1,028,452 integral points still inject into P_2048, whereas only 1,028,106 points occur in P_1024. The 346 surplus points form precisely 346 two-point fibers; counting the associated kernel classes gives 112 at (0,1,1), 120 at (1,0,1), and 114 at (1,1,0). At radius 26 the remaining scalar class occurs, in 478 unordered pairs. At radius 27 the other three previously absent classes occur in 164,112 and 192 unordered pairs for codes 1,2,7, respectively (code=4u+2v+w). The archive includes actual pairs of four-coordinate lifted matrices witnessing every class.

Through radius 26 the complete integral projective ball still injects into P_2048 (1,664,074 points). At radius 27 it has 2,692,532 points and only 2,692,205 distinct P_2048 images. The shortest nontrivial absolute principal projective relator for this reduction has length 54, by the same split and mod-two parity. Its associated signed principal systole is also 54: a short nontrivial integral lift reducing to ±I is not a pure multiple T^(2048k), and rotation signs permit the lift reducing specifically to I. This last assertion concerns the genuinely infinite integral principal kernel, distinct from the eight finite residues in the table.

The verifier uses the already-audited positive integral halfword enumeration to form a sorted pair key consisting of the canonical reduction modulo 1024 and the four high coordinate bits of its consistently signed lift modulo 2048. It visits integral balls, not all six billion signed matrices. Equality of projective labels at each of the two moduli is exact. It computes the displayed kernel class by multiplying X⁻¹Y in the true ring, and checks the congruence explicitly. The separate 2048 full spectrum project makes no use of the numbers in this paper; two direct full Borel charts independently verified that all seven distances are greater than 47.
