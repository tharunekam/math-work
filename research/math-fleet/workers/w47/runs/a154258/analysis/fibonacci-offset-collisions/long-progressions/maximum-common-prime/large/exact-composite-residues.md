# The exact starting residues for an arbitrary positive modulus

Fix a positive modulus $M$. Let $r$ be the least positive index with $M\mid F_r$ and put $T=r/\gcd(r,6)$. Write $x_j=F_{6j+11}+F_{3j+4}^2$, $d_j=F_{6j+12}$ for the first offset and difference of the odd six-term family. Then
$
M\mid d_j\quad\Longleftrightarrow\quad T\mid(j+2).
$
Across these parameters there are at most two residue classes of the starting offset. Put $y=x_{3T-2}\bmod M$. If $(j+2)/T$ is even then $x_j\equiv2\pmod M$. If it is odd then $x_j\equiv y\pmod M$. Each of the indicated classes occurs at arbitrarily large parameters. They may coincide for a composite modulus. The starting input with fixed common prime $p$ has the indicated residue translated by $p$.

The strong divisibility identity for the Fibonacci sequence gives $M\mid F_n$ exactly when $r\mid n$, proving the first equivalence. Set $u=6T$, so that $F_u=0\bmod M$, and put $c=F_{u+1}$. The addition formula gives $F_{u+i}=cF_i\bmod M$ for every $i\ge0$. Cassini gives $c^2=1\bmod M$, because $u$ is even. Increasing $j$ by $2T$ advances the ordinary Fibonacci index by $2u$, and the squared index by $u$. Consequently the entire offset retains its residue. Among parameters with $T\mid(j+2)$, the parity of $(j+2)/T$ selects between the classes represented by $2T-2$ and $3T-2$.

At $j=2T-2$, the squared index is $u-2$ and the ordinary index is $2u-1$. Running the recurrence backward gives $F_{u-1}=c$ and $F_{u-2}=-c\bmod M$. Doubling gives $F_{2u-1}=F_u^2+F_{u-1}^2=c^2=1\bmod M$. The offset therefore has residue 2. Adding any multiple of $2T$ to either initial parameter gives infinitely many occurrences.

The independent replay computes the exact period of each adjacent Fibonacci pair modulo $M$, including $M=1$. It checks every parameter in a full period and tests the phase prediction at each admissible step. Of the first 3,000 positive moduli, 519 have one starting class and 2,481 have two. For example, modulus 8 gives classes 2 and 6, modulus 15 gives only 2, and modulus 77 gives 2 and 35. This statement describes the explicit six-term family. The global six-term upper bound for any common prime was proved separately.
