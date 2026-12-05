# Coefficient-one search through the tenth horizon

At coefficient one, the required ranks at horizons nine and ten are 513 marks through 2,621,440 and 1,025 marks through 11,534,336. These experiments illustrate why optimizing only the terminal count loses information about the intervening cutoffs. Their inputs are integer marks, starting at zero.

| Construction | Number of marks | Last mark | Number through the horizon-nine cutoff | Number through the horizon-ten cutoff |
|---|---:|---:|---:|---:|
| Staged residue search | 939 | 11,523,716 | 545 | 939 |
| Unrestricted terminal mark | 1,025 | 14,756,634 | 548 | 937 |
| Parity with modular lifts | 1,066 | 11,519,787 | 419 | 1,066 |

All three files were checked separately by enumerating their positive differences. Their distinct-difference counts are 440,391, 524,800 and 567,645. The first two satisfy the coefficient-one ranks through horizon nine. The parity construction first falls short at horizon seven, where it has 121 marks and needs 129.

For the parity construction take F to be the first 105 terms left after deleting 1 from the inherited greedy list, and retain the even marks 2F. At p=1009 take the least primitive root g modulo p and the modular Sidon residues s_i=i+(p−1)((i−g^i) mod p) modulo p(p−1). Translate by −s_504. Visit all nonnegative representatives u in increasing order with 2u+1 at most the terminal cap. Use each residue at most once. Reject u if 2u+1 is a sum in F+F, or if a previously selected v gives u−v in the positive differences of F or u+v+1 in F+F. Keep 2u+1 for every selected u. Varying the old population, prime and phase produced 1,080 trials. The saved example minimized the sum of the positive dyadic population shortfalls within this sweep. This objective establishes no optimality over other constructions.

A separate test kept all 513 marks of the inherited coefficient-one witness and built a new ruler in a translated terminal interval. Its length was limited to floor((11,534,336−2,238,756−1)/2)=4,647,789, so all cross differences could be separated from both sets of internal differences. Increasing greedy placement avoiding the old differences yielded 330 extra marks. An exhaustive conflict-graph check for the fixed parity construction gives an exact maximum of 122 marks at horizon seven with its earlier caps. A separate construction subsequently met all the coefficient-one caps through horizon ten. [Coefficient-one construction](D1-H10.md) · [Coefficient-two construction through horizon eleven](D2-H11.md)
