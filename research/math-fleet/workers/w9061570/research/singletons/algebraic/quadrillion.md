# Algebraic factors in the final-prime construction through one quadrillion

Let the ordered cofactor be $F$ with decimal code $C$. For $q$ of $L$ digits and multiplicity one, a fixed point requires
$$
(F-10)q=10C10^L+1.
$$
The inequalities $10C<F-10\le100C$ and $\gcd(10C,F-10)=1$ follow. Write $c$ for $C$ after deleting trailing decimal zeros.

**Through $F\le10^{15}$, exactly two cofactor families admit a reducible numerator polynomial on a positive-step arithmetic progression of admissible digit lengths.** One of the two is composite at every admissible length. In the other, one of three parameter classes is identically composite.

For a progression $L=a+hn$, $h>0$, a nontrivial factorization of $C10^{a+1}X^h+1$ over the rationals is equivalent to one for its reciprocal $X^h+C10^{a+1}$. By the binomial irreducibility criterion, the positive number $C10^{a+1}$ must either be a $p$th power for some odd prime $p\mid h$, or equal $4z^4$ with $4\mid h$ and $z$ rational. The normalized code $c$ must consequently be an odd power, or have one of the forms $4v^4,25v^4$, with integral $v$. Indeed its valuations away from two and five must be divisible by four in the latter case, while $v_2(C)-v_5(C)\equiv2\bmod4$. Conversely these normalized forms are exactly the possible ones before imposing the arithmetic condition on $L$. Include $c=1$ for the odd-power case. [Koley and Reddy, Theorem 1](https://arxiv.org/abs/2006.03787)

Two independent searches enumerate every such code $C<(10^{15}-10)/10$ and every valid ordered parse into increasing primes and positive exponents. One generates powers by degree and parses from the least prime forward. The other generates powers by base, uses BigInt for every product comparison, and parses from the greatest prime backwards. Both give 85,495 candidate codes and the same ten $(F,C)$ pairs. The original modulus is $D=F-10$. Seven pairs have a divisor $m\mid D$ and integers $u,y$ such that $10Cy=-1\bmod m$, $10^u=1\bmod m$, but $y^u\ne1\bmod m$. An eighth pair has conflicting projected logarithms at two factors of $D$. The archived verifier checks all eight obstructions and the local orders and discrete logarithms for the two integral families.

| $F$ | $C$ | All admissible lengths | Consequence |
|--:|--:|:--|:--|
| 27,105,039,309,803 | $9091^3$ | $L=1161341984564+12963279669890t$ | Every $t\equiv0\bmod3$ is composite. |
| 578,125,288,536,233 | $28611^3$ | $L=59768269830854+96352620190308t$ | Every $t\ge0$ is composite. |

The first cofactor is $7^5\,13^3\,734057$. The second is $23^4\,2065906313$. For every listed composite class, $L+1$ is divisible by three. Writing $x=\sqrt[3]{C}\,10^{(L+1)/3}$ gives $10C10^L+1=(x+1)(x^2-x+1)$. Both factors exceed $D$. If $(10C10^L+1)/D$ were prime, it would divide one of these factors. The other factor is larger than $D$, so the quotient is greater than the first factor as well, a contradiction.

For the first family the period is two modulo three. Thus in the two other residue classes, $C10^{L+1}$ is not a cube, and the prime 9091 has valuation three in the coefficient. No other odd-power or exceptional fourth-power factorization is possible on any further arithmetic refinement of either class. In the second family the period is a multiple of three, so there is always the displayed cubic factorization. For both exceptional classes, taking $X=10^n$ in the nonconstant polynomial factors gives the same numerical factorization.

The separate Lean source proves the unrestricted implication for the second cofactor directly from $Dq=10C10^L+1$. It suffices to work modulo 60,427. There $10^L=36518$, $10^{10071}=59355$, $36518^{10071}=1071$, and $59355$ has order three, with square 1071. Therefore $L\equiv2\bmod3$. No $L<32$ satisfies the first congruence. For $L\ge32$, both factors in the cubic factorization exceed $D$.

Run `node quadrillion.mjs`. The accepted status of the separate Lean source is determined by the pinned kernel run.
