# Multiplicative propagation and four-coordinate descent on the pointwise problem

Write $A(n)$ for Sun's predicate and $H(n)$ for its number of distinct exponent quadruples. The following checks concern a proposed way to derive a contradiction from a single exceptional integer.

## Reversible powers of four

If $2\mid n$, every representation of $4n$ has all its coordinates even. Indeed four odd squares have sum 4 modulo 8, and the number of odd coordinates must be either zero or four by reduction modulo 4. Consequently dividing all four coordinates by 2 decreases both restricted powers-of-two exponents by 1 and yields a representation of $n$. The inverse doubles all four coordinates. Thus $A(4n)\Longleftrightarrow A(n)$ and $H(4n)=H(n)$ for even $n$. A hypothetical even counterexample propagates to every $4^t n$. This orbit has density zero and therefore does not contradict a positive-density estimate.

For odd $n$ the same reasoning gives $H(4^t n)=H(4n)$ for every $t\ge1$. At $4n$ itself there is also an all-odd branch. Its restricted coordinates have the form $3^b,5^d$. For instance $H(2\cdot4^t)=1$ for every $t$, so no logarithmically growing multiplicity lower bound is possible uniformly before removing the powers of four.

## A test of the usual fixed quaternion rotations

The all-odd representation $4\cdot5679=81^2+125^2+1^2+23^2$ does not descend to a Sun representation by a signed Hadamard matrix divided by 4. Every integral coordinate of any such transform is among the absolute values $5,17,46,57$, by enumerating the sixteen signed sums. None is of the form $2^a3^b$. The integer $5679$ itself is represented, for example by $1^2+5^2+18^2+73^2$. The example distinguishes a failed transform of one source representation from a failure of the predicate.

In fact no fixed finite collection of rational linear norm similarities $T$ with $T^\top T=I/4$ can descend *every individual* all-odd representation of $4n$ to a Sun representation of $n$, even on $n\equiv7\bmod8$. The finite collection may include any chosen signed coordinate permutations.

Here is a proof. Take the prospective first row of each matrix and clear a common denominator $D>0$. If its integer numerator row is supported only in the first coordinate then the actual nonzero entry is $\pm1/2$, because $TT^\top=I/4$. Applied to odd $u=3^b$ this row is never integral. For each remaining row write its numerator as
$$
 F=\alpha u+\beta v+\gamma x+\epsilon y,\qquad
 (\beta,\gamma,\epsilon)\ne(0,0,0).
$$
Choose initial $b_0,d_0$ divisible by 16, $x_0\equiv1\bmod32$ and $y_0\equiv5\bmod32$, so that for all these rows both integers
$$
 F_2=\alpha3^{b_0}+\beta5^{d_0}+\gamma x_0+\epsilon y_0,\qquad
 F_3=\beta5^{d_0}+\gamma x_0+\epsilon y_0
$$
are nonzero. This is possible: first choose $d_0=16$ and vary $b_0$ to avoid the finitely many forbidden equalities for rows with $\gamma=\epsilon=0$. Their $F_3$ is already nonzero. The remaining forbidden equalities are finitely many proper affine lines in $(x_0,y_0)$, which cannot cover the full lattice coset with the prescribed residues. Positive choices suffice.

Take $K$ larger than all $v_2(F_2)$ and $v_3(F_3)$ and at least 5. Choose a positive $L$ divisible by 16 and by the orders of 3 and 5 modulo $2^K$ and of 5 modulo $3^K$. For $j=1,2,\ldots$, set
$$
 b=b_0+Lj,\quad d=d_0+Lj,\quad
 x=x_0+32\cdot6^K(10^L)^j,\quad
 y=y_0+32\cdot6^K(20^L)^j .
$$
At all sufficiently large $j$, each row value $F$ is $F_2\bmod2^K$ and $F_3\bmod3^K$. Its valuations at 2 and 3 therefore stay fixed. Its absolute value tends to infinity, because the nonzero coefficients of the four varying coordinates have distinct exponential growth rates. If $|F|/D$ were a positive integer with no prime factors except 2 and 3, the valuations at 2 and 3, together with the fixed part of $D$ supported away from those primes, would bound $|F|$. Thus all the rows fail simultaneously for sufficiently large $j$. Finally $u^2,v^2,x^2,y^2$ have residues $1,1,1,25\bmod32$ respectively, and the input squared norm is $28\bmod32$ as required.

This obstruction permits norm transformations depending on the input without a predetermined finite menu. It also permits a descent choosing a different representation of $4n$. Existence of either type of successful global procedure remains unresolved.
