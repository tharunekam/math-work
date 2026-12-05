# Sharp growth bounds for Sidon sets recognized by digit grammars

Let $A$ be a Sidon set of natural numbers, so an equality between two sums of two members identifies the summands up to exchange, including repeated summands. Fix a base $b\ge2$. Write $A(x)=|A\cap[1,x]|$, and recognize positive integers by their canonical digits, most significant first.

| Class of the canonical digit language | Bound on $A(x)$ | An attainable order |
| --- | --- | --- |
| Regular | $O(1+\log x)$ | $\Theta(\log x)$ |
| Linear context-free | $O((1+\log x)^2)$ | $\Theta((\log x)^2)$ |
| Context-free | $O((1+\log x)^3)$ | $\Theta((\log x)^3)$ |

The constants can depend on the fixed grammar and base. Consequently every set in the table satisfies the conclusion of Erdős 1191(i), with the normalized count actually tending to zero. Sharpness holds separately for every base.

## Why the upper bounds hold

A union and Minkowski-sum circuit computes finite sets of integers from singletons. A Sidon output of size at least two has at most as many elements as the circuit has wires. To see this, first prune unused and empty alternatives. Choosing a sibling value at every addition along any path translates the entire support of the starting gate into the output. Nontrivial sets $S,T$ cannot both supply two distinct elements to such an addition: the four entries $s+t,s'+t,s+t',s'+t'$ exhibit two different pairs of the same sum. The middle entries may coincide. Every productive addition consequently translates one operand by a singleton. In the resulting graph of translations and unions, a gate with at least two elements admits only one total shift into the output, by the same four-entry argument. Trace an output element backwards until the first singleton. The edge from this singleton to its nonsingleton parent accounts for at most one output value, since its child value, edge shift and parent's total shift are fixed. This proves the wire bound. Gashkov's stronger circuit bound counts union gates. [Jukna's account and reference to Gashkov](https://web.vu.lt/mif/s.jukna/tropical/sidon-inside.html)

Pad the canonical positive words with leading zeros to length $n$. The length-$n$ accepted values now comprise **all** positive elements of $A$ below $b^n$. Prefixing $0^*$ preserves each of the three language classes. For a linear grammar, add a fresh start symbol with the choices to emit a leading zero and recur, or switch to the old start symbol.

In a fixed finite automaton, the layered graph has $O(n)$ transition edges. Reading digit $d$ at position $p$ contributes $d b^{n-1-p}$. For a fixed linear grammar, a rule $V\to uBw$ determines both boundaries of the middle substring once the enclosing interval is specified. Each alternative in the interval chart is a translation by the numerical contribution of $u$ and $w$. There are $O(n^2)$ alternatives. Eliminate unit productions by their finite transitive closure; every remaining recursive rule consumes a terminal or is a terminal leaf, so the interval chart is acyclic. Empty terminal leaves can be handled as zero-length words.

For a fixed context-free grammar in Chomsky normal form, each binary production on a span $[i,j)$ has one split $i<k<j$. Its positioned contributions form a Minkowski sum. The $O(n^3)$ alternatives give a circuit with $O(n^3)$ wires, including the binary unions. The wire bound gives each entry of the table by taking $n=\lfloor\log_b x\rfloor+1$.

## A Sidon set attaining cubic growth

For $a,b,c\ge0$, use $b$ here as a parameter and take the positional base to be three. Define six successive row values
$$
(a,\ a+b,\ a+2b,\ a+2b+c,\ a+2b+2c,\ 2a+2b+2c)=(r_0,\ldots,r_5).
$$
The mark $M(a,b,c)=\sum_{j=0}^5 3^{6r_j+j}$ has six digits equal to one. Its word is
$$
1\,0^{6a}\,1\,0^{6c}\,1\,0^{6c}\,1\,0^{6b}\,1\,0^{6b}\,1\,0^{6a}.
$$
Its length is $12(a+b+c)+6$, and the zero runs uniquely determine the triple. A grammar for these words is given by the following productions; $Z$ abbreviates the terminal string of six zeros.

```text
S → 1 O
O → Z O Z | 1 P 1 P 1
P → Z P Z | 1
```

In the sum of two marks there are no carries. The positions modulo six identify the unordered pair of values of each particular row, with multiplicity. Put $x=a,\ y=a+2b,\ z=a+2b+2c$. The rows give $x,y,z$ and, after doubling the two midpoint rows, all three sums $x+y,y+z,x+z$.

For two coordinates, their two value multisets and the multiset of their paired sums determine the unordered pair of coordinate pairs. Indeed, exchanging the proposed partners can preserve the sum multiset only if the two first-coordinate values agree or the two second-coordinate values agree. In either event the resulting pair of records is the same. Applying this to each coordinate pair determines the two triples: choose any coordinate with distinct values to label the records; each of the other coordinates is then determined by its marginal with that one. If all coordinates tie, the records are identical. Finally $x,y,z$ recover $a,b,c$. This proves that the marks form an infinite Sidon set.

A mark lies below $3^{12t+6}$ exactly when $a+b+c\le t$. Hence its population at the cutoff is
$$
A(3^{12t+6}-1)=\binom{t+3}{3}.
$$
The number of words of length $12t+6$ is $\binom{t+2}{2}$; all other exact lengths are empty. Monotonicity between successive cutoffs gives $A(x)=(\log_3 x)^3/(6\cdot12^3)+O((1+\log x)^2)$.

Setting $c=0$ gives a Sidon subset with quadratic growth. Its grammar is linear: fix the first occurrence of $P$ in the base production of $O$ to the terminal word $1$, leaving just one variable in that right-hand side. Powers of the positional base furnish the regular example.

For a prescribed base $B\ge2$ take the same six exponents in radix $B^2$. Two marks still add without carries. In base $B$, replace the leading high-radix one by a single one, and every subsequent high-radix digit $d$ by the two-digit block $0d$. The grammar can emit the initial one separately and replace each terminal in the remaining rules by its block. Thus the grammar class is preserved, and every word length becomes twice the old length minus one.

## Possible growth orders

The bounds imply sparsity of the canonical language. For a sparse context-free language, the number of words at an exact length is eventually a quasipolynomial with rational coefficients. Let $d$ be the maximum degree of a nonzero constituent if the set is infinite. Its leading coefficient on every degree-$d$ constituent is positive because word counts are nonnegative. Summing the constituent polynomials over their residue classes gives $C n^{d+1}+O((1+n)^d)$ words of length at most $n$, with rational $C>0$. Interpolating within one digit length costs $O((1+n)^d)$. It follows that $A(x)=C(\log_b x)^r+O((1+\log x)^{r-1})$, with $r=d+1$ in $\{1,2,3\}$; the first two classes in the table further bound $r$ by one and two. [D'Alessandro, Intrigila and Varricchio, Theoretical Computer Science 356 (2006), 104–117](https://doi.org/10.1016/j.tcs.2006.01.037)

The unrestricted Erdős problem allows arbitrary Sidon sets. This result identifies and attains the full range of counting exponents in the stated digit-language classes.
