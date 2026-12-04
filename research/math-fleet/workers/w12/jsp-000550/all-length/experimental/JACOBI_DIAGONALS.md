# The diagonal and antidiagonal also admit a length-five character model

Put $F(X)=X(X^2-1)(X^2-4)$ and consider an integral product solution
$aF(y)=bF(x)$ with $x=n+3$, $y=m+3$. Keep the five row forms $x+c_i$
and five column forms $y+c_j$, $c_i,c_j\in\{-2,-1,0,1,2\}$, with
the prime-to-6 packets of JACOBI_CELL_FEASIBILITY.md. Introduce the
additional forms $D_\epsilon=y-\epsilon x$ for $\epsilon\in\{1,-1\}$.
For disjoint intervals these forms are positive.

## Exact factorization along each line

Let $W_{ij}$ be the pairwise coprime rough packets and
$S_\epsilon=\{(i,j):c_j=\epsilon c_i\}$. Then
$$
   D_\epsilon=h_\epsilon\prod_{e\in S_\epsilon}W_e
$$
where $h_\epsilon$ is a positive integer supported on the primes dividing
$6(b-\epsilon a)$. Every packet on the line divides $D_\epsilon$.
For any prime $p\ge5$ on another packet the residue of $D_\epsilon$
is $\epsilon c_i-c_j$, a nonzero integer of absolute value at most 4.
If $p$ is outside every packet, then $F(x)$ is a unit there, and the
identity
$$
 a D_\epsilon\frac{F(y)-F(\epsilon x)}{y-\epsilon x}
 =(b-\epsilon a) F(x)
$$
shows $v_p(D_\epsilon)\le v_p(b-\epsilon a)$. Lastly at a line packet
of valuation $w>0$, the divided difference reduces modulo $p$ to
$F'(-c_j)$, which is a unit. Thus
$v_p(D_\epsilon)=w+v_p(b-\epsilon a)$. These observations give the
claimed factorization and exact excess at a line-owner prime.

## Conditions included in the character model

There are now twelve forms $L$ with each quotient $A_L=L/h_L$ equal
to the product over its support $S_L$. For original forms $h_L$
is the exact 2,3-part of the term. At every packet $e$ outside $S_L$,
impose
$$
 \sum_{f\in S_L}\lambda_e(W_f)=\lambda_e(L(-c_i,-c_j)h_L).
$$
At each packet $e=(i,j)$ let $\eta=bF'(-c_i)/(aF'(-c_j))$.
The normalized tangent coefficients of a row, column and diagonal
through it are, respectively, $1/h_L$, $\eta/h_L$,
$(\eta-\epsilon)/h_L$. For forms $L,G$ through the same packet put
$T_e(L,G)$ equal to the ratio of these coefficients. In the local
models tested below all extra bad primes are placed off both diagonals;
all tangent coefficients used as ratios are units at their packet
primes. The product equation divided by $W_e$ yields the tangent-unit
equation
$$
 \sum_{f\in S_L\triangle S_G}\lambda_e(W_f)=\lambda_e(T_e(L,G)).
$$
For a genuine solution at a prime on the diagonal that divides
$b-\epsilon a$, the divided-difference identity above permits the
common powers in $h_\epsilon$ and $b-\epsilon a$ to be cancelled first.

Two supports of different forms are disjoint or meet in one cell.
For each pair first impose their aggregate reciprocity equation: sum
the evaluations of $L/h_L$ at the off-support packets of $G$, and
the evaluations of $G/h_G$ at the off-support packets of $L$. If they
meet at $e$, add $\lambda_e(-T_e(L,G))$. The result must equal
$\pi(A_L)\pi(A_G)$. This follows by the same factorization and
quadratic reciprocity as the row-column equation of
JACOBI_CELL_FEASIBILITY.md. Also impose all multiplicative character
sums for the twelve products $A_L$.

Once the packet characters have been chosen, impose every off-support
equation and all on-support tangent equations against the corresponding
row; the remaining tangent equations follow by taking differences.
The unknowns in this second system are again the 300 signs of all
unordered packet pairs. Reversal uses quadratic reciprocity.

## Local models and computation

For each of the seven ratios the program chooses one local owner in each
interval at 2 and 3 with equal maximal exponent 7. It fixes the earlier
owner unit and lifts the later one digit by digit in the product equation,
after dividing out its common power; the derivative in the unit is
a unit. At the extra primes $p=5$ and $p\ge5$ dividing $(b-a)(b+a)$,
place an exact $p^2$ on the common cell with $x\equiv-1$, $y\equiv0$.
This cell lies off both additional lines. The resulting $h_\epsilon$
in these local models has prime factors only 2 and 3. The CRT produces
ordinary integer representatives for the local data. The implementation
checks the common local maxima and product congruence at every one of
these primes with at least five further unit digits at 2,3 and two at
each extra prime. It does not impose the global integer product equation
on these representatives.

Each packet has character bits at $-1,2,3$, 5 and all the extra primes.
For a fixed bad prime $p$, its square factor on the designated packet
is removed when reading that packet's character at $p$. Then the
product along any support has character $(p/(A_L/p^{v_p(A_L)}))$,
as imposed in the code. These prescribed squares leave all mutual
Jacobi symbols between different packets unchanged.

All seven ratios have a model after both systems are solved and the
returned vectors are substituted in every equation. The formal packets
may be taken to be distinct new primes, with the prescribed extra
squares multiplied into the designated packet. For each new prime,
its residue modulo 24 prescribes the first three bits; at the extra
primes its residue can realize each further bit using reciprocity.
Prescribe the Legendre signs at all earlier packet primes and use the
Chinese remainder theorem and Dirichlet's theorem. This realization
concerns the character table. It need not realize the twelve specified
integer products or their full congruences. One model for each ratio
suffices to establish the limitation of this test; no exhaustive
classification of every local signature is claimed for twelve lines.

The four distinct overlapping equal-LCM controls with earlier starts
0, 4, 9 and 14 satisfy the off-support and tangent equations when actual
packet Jacobi symbols are directly substituted. These controls impose
the product-character totals at $-1,2,3$; their bad-prime assignments
can differ from the square placements forced in the synthetic models.

    python3 jacobi_diagonals.py > jacobi-diagonals.json
