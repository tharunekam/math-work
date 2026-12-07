# Binary cubes and sign pairs in the first signed row

Let $a_0=1,a_1,a_2,\ldots\in\{-1,1\}$ be the signs in the row of weight one. Suppose the full product of nine signed rows of weights $1,\ldots,9$, each with constant term one, has coefficients in {−1,0,1} through the degree indicated. Every statement below leaves all eight other rows free.

| Flat through | Necessary condition on the first row |
|---:|---|
| 53 | Some coordinate three-dimensional Boolean cube of binary indices in {0,…,53} has sign product −1. |
| 59 | Such a cube in {0,…,59} can be chosen with the units bit as one of its three coordinate directions. |
| 67 | The pair signs $a_{2j}a_{2j+1}$ through degree 67 cannot be extended to a sequence of any period at most ten. |
| 71 | The adjacent changes of the pair signs have binary linear complexity at least six. |

A coordinate cube varies its nominated binary digits over all choices and holds the other digits fixed. In particular no quadratic polynomial over the binary field, evaluated on the binary digits of the indices, can give the first row of an infinite solution by the rule $a_n=(-1)^{f(n)}$. The degree-59 condition leaves arbitrary signs at every even index, subject only to the tested pair products. A periodic pair-sign mask also permits arbitrary independent even-index signs.

## Necessary equations

Write $A=\sum a_nx^n$ and let $C$ be the full putative product. The support of $C$ mod 2 is the reciprocal of $\prod_{w=1}^9(1-x^w)$ mod 2. Thus each odd coefficient in that parity sequence gives a choice of −1 or +1, and each even coefficient is zero. For a series $S(0)=1$ write $g_S(n)=[x^n]xS'/S$. Multiplication adds the ghosts. If $\gcd(n,210)=1$, none of the weights 2 through 9 divides $n$, giving $g_C(n)=g_A(n)$. Reflection $x\mapsto-x$ allows $a_1=+1$. It adds the units digit to the binary sign function and multiplies each pair sign by the same constant, preserving all four properties.

Put $b_j=(1-a_{2j}a_{2j+1})/2$ and $s_n=(1-a_n)/2$; we have $b_0=0$ after reflection. All arithmetic on these bits is over the field of two elements. A polynomial sign function of degree at most two on an index prefix satisfies $\sum_{z\subseteq n}s_z=0$ whenever $n$ uses more than two binary digits. Here subset means bit containment. Conversely these equations determine all such high-degree entries successively and give a polynomial extension. Equivalently, every coordinate three-cube ending in that prefix has even bit sum. To prove this last equivalence, choose any three one-bits at the upper corner of a cube. Once all smaller values agree with the polynomial determined by monomials of degrees at most two, the cube fixes the value at its upper corner. The same argument applies for any degree, with cubes of dimension one greater.

For a cube that must include the units bit, take the derivative along that bit. Its values are $b_j$. Absence of a negative three-cube with the units bit is equivalent to $b_j$ being linear in the binary digits of $j$ after normalization. These masks are the Walsh characters. The projected searches for periods directly test $b_{j+p}=b_j$ for some $1\le p\le10$. For the last line put $d_j=b_{j+1}+b_j$. Binary linear complexity at most five means that five arbitrary initial bits and one fixed binary linear feedback rule generate all subsequent $d_j$. The finite prefix extends by that same rule. Zero feedback and leading zeros are allowed. In each pair search the identically zero mask satisfies $A(x)=(1+x)E(x^2)$, whose ghost at each positive odd degree equals one. Its eleven rough ghosts up to 43 match no admissible target.

## Reproduction and checks

Run `python3 -I replay.py` in this directory. The programs need a C++17 compiler and use only the standard libraries.

The first method computes the derivative quotient by the Newton recurrence, using the field of 65,521 elements. It enumerates possible ternary targets through 43, stores prefix hashes for early rejection, and checks all the residue coordinates at every successful join. The second method forms the reciprocal series first, then takes its explicit product with the derivative in the field of 1,000,003 elements. It uses full coordinate vectors as keys, fixed normalized target sign at degree one, and a union of all allowed partial pair masks. The two codes independently generate the period, binary recurrence and character patterns. For unrestricted quadratic and cubic phases the second code derives each constrained sign from the appropriate coordinate face. Both methods advance raw and target coefficients jointly after the initial join. They exhaust a class if no branch reaches 99. A successful branch through 99 terminates the corresponding search.

| Restriction | Highest degree surviving the necessary equations |
|---|---:|
| Quadratic binary phase on the raw signs | 52 |
| Linear binary phase on the pair signs | 58 |
| Period at most ten on the pair signs | 66 |
| Feedback of order at most five on the adjacent pair changes | 70 |
| Cubic binary phase on the raw signs | At least 99 |

Every positive example in the primary output files passes an exact integer check. The checker divides $C$ by $A$ and recursively removes factors $1+v_nx^n$ in increasing degree; any nonzero $v_n$ at a rough degree fails the check. This is equivalent to the rough ghost equations because each removed nonrough factor has logarithmic derivative supported on its own multiples. The checker also certifies admissible ternary parity and the exact raw sign restriction. Thus the four terminal cutoffs in this table are sharp for the stated necessary equations. The corresponding first-row conditions hold for genuine signed products by implication. The cubic example illustrates the remaining difference: exact direct factor reconstruction of the specific raw/target pair succeeds through 37 and fails at 38.
