# The prime-fibre collisions can coexist with an uncovered integer

Take all 1,535 nonunit divisors of $L=3^2\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31=300840735195$. There are 511 cofactor pairs $(d,3d)$ with $3\nmid d$ and 767 pairs $(d,pd)$ with $p\nmid d$ for each $p>3$ dividing $L$. The following residue assignment realizes an active pair in every one of the 158 prime fibres. The pulled-back pair even has distinct residues modulo its common cofactor.

At any modulus $9t$, with $t$ squarefree and coprime to 3, prescribe the residue $1+3(\omega(t)\bmod2)$ modulo 9. For $p=3$, use $d=5,7,11$ for the respective fibres $r=0,1,2$. Set the residue at $3d$ to $r$ modulo 3 and 2 modulo $d$.

For each $p>3$ in the support and $0\le r<p$, use the binary digits of $r$ as a subset mask for the other eight nonternary primes in increasing order. Let $t$ be their selected product, $d=9t$, and prescribe $r$ modulo $p$ at $dp$. Constraints from different primes on the same modulus concern coprime factors. Combine them by CRT. Set the residue at each otherwise unrestricted modulus to 1.

In each witness pair, $p\nmid d$ makes the $d$-class active in every $p$-fibre, and the $dp$-class is active in the specified fibre. For $p=3$ the residues at $d$ and $3d$ differ modulo $d$. For $p>3$ they differ modulo 9 because the additional prime $p$ flips the parity of $\omega(t)$. Since $p$ is invertible modulo $d$, their projected residues also differ. Every assigned residue is nonzero modulo its modulus: the special ternary pairs are nonzero modulo their cofactor, every multiple of 9 is nonzero modulo 3, and the other residues are 1. The integer zero is therefore missed.

This family exhibits the limitation of the active-pair and count conditions. It is not a covering system, or a claim about a least covering period. For a least-period hypothetical cover the counts do exclude any support with $\prod_{q\ne p}(v_q(L)+1)<p$ for some $p\mid L$, by counting the available prime-free cofactors.

**local_pair_example.py** checks the construction with exact integers. Its output records SHA-256 digests of all canonical ASCII rows, sorted by modulus for the residues and by prime and fibre for the witnesses. The script digest is **c88225710f22128718ca3adbd5f394e8f6bb82d9016f7f345291b7a5f257ce13**. The output digest is **f33aa0ea9f7fabf0165b33c7e34abaf6e9f26ebba90cd2991d1d138211d4ef9d**.
