# Sharp growth bounds for Sidon sets recognized by digit grammars

Let $A$ be a Sidon set of natural numbers, so an equality between two sums of two members identifies the summands up to exchange, including repeated summands. Fix a base $b\ge2$. Write $A(x)=|A\cap[1,x]|$, and recognize positive integers by their canonical digits, most significant first.

| Class of the canonical digit language | Bound on $A(x)$ | An attainable order |
| --- | --- | --- |
| Regular | $O(1+\log x)$ | $\Theta(\log x)$ |
| One-counter automaton, including silent moves | $O((1+\log x)^2)$ | $\Theta((\log x)^2)$ |
| Linear context-free | $O((1+\log x)^2)$ | $\Theta((\log x)^2)$ |
| Context-free | $O((1+\log x)^3)$ | $\Theta((\log x)^3)$ |

The constants can depend on the fixed grammar and base. Consequently every set in the table satisfies the conclusion of Erdős 1191(i), with the normalized count actually tending to zero. Sharpness holds separately for every base.

## Why the upper bounds hold

A union and Minkowski-sum circuit computes finite sets of integers from singletons. A Sidon output of size at least two has at most as many elements as the circuit has wires. To see this, first prune unused and empty alternatives. Choosing a sibling value at every addition along any path translates the entire support of the starting gate into the output. Nontrivial sets $S,T$ cannot both supply two distinct elements to such an addition, since the four entries $s+t,s'+t,s+t',s'+t'$ exhibit two different pairs of the same sum. The middle entries may coincide. Every productive addition consequently translates one operand by a singleton. In the resulting graph of translations and unions, a gate with at least two elements admits only one total shift into the output, by the same four-entry argument. Trace an output element backwards until the first singleton. The edge from this singleton to its nonsingleton parent accounts for at most one output value, since its child value, edge shift and parent's total shift are fixed. This proves the wire bound. Gashkov's stronger circuit bound counts union gates. [Jukna's account and reference to Gashkov](https://web.vu.lt/mif/s.jukna/tropical/sidon-inside.html)

Pad the canonical positive words with leading zeros to length $n$. The length-$n$ accepted values now comprise **all** positive elements of $A$ below $b^n$. Prefixing $0^*$ preserves all four classes in the table. For a linear grammar, add a fresh start symbol with the choices to emit a leading zero and recur, or switch to the old start symbol.

In a fixed finite automaton, the layered graph has $O(n)$ transition edges. Reading digit $d$ at position $p$ contributes $d b^{n-1-p}$. For a fixed linear grammar, a rule $V\to uBw$ determines both boundaries of the middle substring once the enclosing interval is specified. Each alternative in the interval chart is a translation by the numerical contribution of $u$ and $w$. There are $O(n^2)$ alternatives. Eliminating unit productions by finite transitive closure leaves recursive rules that consume at least one terminal. The resulting interval chart is acyclic. Empty terminal leaves can be handled as zero-length words.

For a fixed context-free grammar in Chomsky normal form, each binary production on a span $[i,j)$ has one split $i<k<j$. Its positioned contributions form a Minkowski sum. The $O(n^3)$ alternatives give a circuit with $O(n^3)$ wires, including the binary unions. The wire bound gives each entry of the table by taking $n=\lfloor\log_b x\rfloor+1$.

For a one-counter automaton, a shortest accepting computation on an input of length $n$ needs height at most $q^2(n+1)$, where $q$ counts its states after padding and normalization. Its bounded configuration graph therefore has $O(n^2)$ edges. Contracting silent cycles gives the same union-and-translation bound. A deterministic one-turn one-counter automaton attains the quadratic order. [Height proof and sharp example](ONE-COUNTER.md)

## A Sidon set attaining cubic growth

For $a,b,c\ge0$, use $b$ here as a parameter and take the positional base to be three. Define six successive row values
$$
(a,\ a+b,\ a+2b,\ a+2b+c,\ a+2b+2c,\ 2a+2b+2c)=(r_0,\ldots,r_5).
$$
The mark $M(a,b,c)=\sum_{j=0}^5 3^{6r_j+j}$ has six digits equal to one. Its word is
$$
1\,0^{6a}\,1\,0^{6c}\,1\,0^{6c}\,1\,0^{6b}\,1\,0^{6b}\,1\,0^{6a}.
$$
Its length is $12(a+b+c)+6$, and the zero runs uniquely determine the triple. The grammar below uses $Z$ for the terminal string of six zeros.

```text
S → 1 O
O → Z O Z | 1 P 1 P 1
P → Z P Z | 1
```

In the sum of two marks there are no carries. The positions modulo six identify the unordered pair of values of each particular row, with multiplicity. Put $x=a,\ y=a+2b,\ z=a+2b+2c$. The rows give $x,y,z$ and, after doubling the two midpoint rows, all three sums $x+y,y+z,x+z$.

For two coordinates, their two value multisets and the multiset of their paired sums determine the unordered pair of coordinate pairs. Indeed, exchanging the proposed partners can preserve the sum multiset only if the two first-coordinate values agree or the two second-coordinate values agree. In either event the resulting pair of records is the same. Applying this to each coordinate pair determines the two triples. Choose any coordinate with distinct values to label the records. Its marginal with either remaining coordinate assigns that coordinate to each record. If all coordinates tie, the records are identical. Finally $x,y,z$ recover $a,b,c$. This proves that the marks form an infinite Sidon set.

A mark lies below $3^{12t+6}$ exactly when $a+b+c\le t$. Hence its population at the cutoff is
$$
A(3^{12t+6}-1)=\binom{t+3}{3}.
$$
The number of words of length $12t+6$ is $\binom{t+2}{2}$. No other length occurs. Monotonicity between successive cutoffs gives $A(x)=(\log_3 x)^3/(6\cdot12^3)+O((1+\log x)^2)$.

Setting $c=0$ gives a Sidon subset with quadratic growth. A linear grammar results by fixing the first occurrence of $P$ in the base production of $O$ as the terminal word $1$, leaving just one variable in that right-hand side. Powers of the positional base furnish the regular example.

For a prescribed base $B\ge2$ take the same six exponents in radix $B^2$. Two marks still add without carries. In base $B$, replace the leading high-radix one by a single one, and every subsequent high-radix digit $d$ by the two-digit block $0d$. The grammar can emit the initial one separately and replace each terminal in the remaining rules by its block. Thus the grammar class is preserved, and every word length becomes twice the old length minus one.

## Possible growth orders

The bounds imply sparsity of the canonical language. For a sparse context-free language, the number of words at an exact length is eventually a quasipolynomial with rational coefficients. Let $d$ be the maximum degree of a nonzero constituent if the set is infinite. Its leading coefficient on every degree-$d$ constituent is positive because word counts are nonnegative. Summing the constituent polynomials over their residue classes gives $C n^{d+1}+O((1+n)^d)$ words of length at most $n$, with rational $C>0$. Interpolating within one digit length costs $O((1+n)^d)$. It follows that $A(x)=C(\log_b x)^r+O((1+\log x)^{r-1})$, with $r=d+1$ in $\{1,2,3\}$. Regularity bounds $r$ by one, and either linear context-freeness or one-counter recognition bounds $r$ by two. [D'Alessandro, Intrigila and Varricchio, Theoretical Computer Science 356 (2006), 104–117](https://doi.org/10.1016/j.tcs.2006.01.037)

The unrestricted Erdős problem allows arbitrary Sidon sets. This result identifies and attains the full range of counting exponents in the stated digit-language classes.

The cubic ternary family consequently has no one-counter recognition in any base. Its canonical ternary words are recognized by a deterministic pushdown automaton. The six digit-one markers determine the successive zero runs. The automaton checks divisibility of their lengths by six in finite control and stores distinct stack symbols for the outer matched pair and each inner matched pair.

## Which leading coefficients occur

Every positive rational leading coefficient occurs for each allowed exponent in every fixed base. For exponent one take the powers of a radix $B\ge3$. For exponent three take the six-one construction above in radix $B$. For exponent two use the three-one marks
$$
B^{3u}+B^{3v+1}+B^{3(u+v)+2},\qquad 1\le u<v .
$$
The positions modulo three distinguish the $u,v,u+v$ measurements, and each column in a pair sum has digit at most two. The two-coordinate recovery argument proves the Sidon property. The word has three ones, separated by $3u$ and $3(v-u)$ zeros, with $3u$ trailing zeros. A deterministic one-turn counter checks the equality of the first and last zero runs. Both inner run lengths are positive multiples of three. A linear grammar can enforce the same conditions by adding matching triples of zeros around the fixed middle expression. At maximum length $n$, the parameters obey $u+v\le\lfloor(n-3)/3\rfloor$. There are $s^2/4+O(s+1)$ pairs with $u+v\le s$. Thus the three seeds have leading coefficients $C_1=1$, $C_2=1/36$ and $C_3=1/(6\cdot12^3)$ relative to $\log_B x$. Within each seed all marks have the same positive number of nonzero digits, and all those digits equal one.

Fix $C\in\mathbb Q_{>0}$ and the desired base $b$. Choose $\ell$ large enough that $m=C\ell^r/C_r$ is an integer. Set $B=b^\ell$, let $M$ be the smallest power of $b$ at least $4m^3$, and require $B>4M$. These choices are compatible since sufficiently large multiples of a fixed denominator give integral $m$, and $m$ grows polynomially in $\ell$. For $0\le i<m$ put
$$
c_i=M+2m^2 i+i^2 .
$$
The tags are in $[M,2M)$ and have a common base-$b$ digit length. If two pairs have the same tag sum, the difference of their quadratic contributions has absolute value less than $2m^2$. The two index sums therefore agree. Equality of the sums of squares now determines the unordered pair of indices.

Take the union of the $m$ dilates $c_i S$ of the appropriate seed $S$. In radix $B$, multiplication replaces every nonzero digit by its tag. In any pair sum the column total is below $B$. A column in $[M,2M)$ identifies a single tag, and a column in $[2M,4M)$ identifies a pair of tags with multiplicity. Dividing each tag's total number of appearances by the known number of positions in a seed mark recovers the tag identities of the two summands. For distinct tags, their positions then give each summand separately. For equal tags, cancel the common multiplier and apply the seed's Sidon property.

In base $b$ the initial tag is written canonically and each following radix-$B$ digit uses a block of length $\ell$. The fixed initial tag length lets finite control identify the copy before decoding the remaining blocks. Fixed terminal replacements preserve regular, linear context-free and context-free grammars. In the quadratic example the decoder executes its one-counter action at the end of each block, preserving the deterministic one-turn restriction.

The copies are disjoint because every mark has a nonzero digit identifying its tag. Each copy contributes the seed count at $x/c_i$, and $\log_B(x/c_i)=\ell^{-1}\log_b x+O(1)$. The leading coefficient of the union is $m C_r/\ell^r=C$.
