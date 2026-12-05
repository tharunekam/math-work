# Context-free Sidon sets have polylogarithmic counting functions

Let a fixed context-free grammar recognize the canonical positive base-$b$ representations of a Sidon set $A$, where $b\ge2$. Then

$$
|A\cap[1,x]|=O_{G,b}((1+\log x)^3).
$$

In particular the normalized counting function in Erdős 1191(i) tends to zero for every such set. A counterexample would have a non-context-free canonical digit language in every base. This conclusion assumes a fixed grammar for the entire set.

## A counting bound for circuits on sets of integers

Consider a finite acyclic circuit over finite sets of nonnegative integers. Its inputs are singletons, and its binary gates take union or Minkowski sum. For a Sidon output of size at least two, its cardinality is at most the number of wires. Gashkov's theorem gives a stronger bound by counting union gates. The following proof of the wire bound suffices here. [Jukna's account of Gashkov's theorem](https://web.vu.lt/mif/s.jukna/tropical/sidon-inside.html)

Delete unused gates and prune empty branches of unions. A sum with an empty operand produces an empty set. Along any path to the output, choose one element from the sibling of each sum gate. This embeds the starting gate's entire support into the output by translation. The same argument works when a subcircuit is shared because the operands of each sum range independently over their supports.

If $s<s'$ and $t<t'$, the four entries $s+t,s'+t,s+t',s'+t'$ cannot all lie in a Sidon set. The smallest and largest sum to the sum of the middle entries, and the smallest differs from both middle entries. The middle entries may coincide. A common translation preserves this obstruction. Every productive Minkowski sum gate consequently has a singleton operand. Replace the gate by a translation of the other operand by that singleton.

The circuit is now a directed acyclic graph of unions and translations. Assign zero shift to union edges and the translation amount to a translation edge. Each path from a gate to the output embeds its support by the sum of the edge shifts. Two different total shifts for a gate of size at least two would again give four forbidden entries. Thus every nonsingleton gate has a unique total shift to the output.

For each output element, trace a path backwards through gates producing it until encountering a singleton. The boundary edge goes from a singleton child to a nonsingleton parent. An individual boundary edge accounts for at most one output value, because the child has one value, the edge has a fixed shift and the parent has a unique total shift. This proves the wire bound. Outputs of size at most one satisfy the bound with an added constant.

## Parsing the digit language

Allow arbitrary leading zeros on the canonical positive words. The resulting language is context-free by closure under concatenation with a regular language. Use a fixed grammar in Chomsky normal form for its nonempty words. At length $n\ge1$, let each chart entry for nonterminal $V$ and positions $[i,j)$ contain the integer values of its derivable substrings, placing digit $d_p$ at position $p$ with weight $b^{n-1-p}$. Terminal productions supply singletons. For a production $V\to XY$ and a split $i<k<j$, combining the two chart entries takes their Minkowski sum. Union over productions and splits gives the parent entry. Working in increasing substring length produces an acyclic circuit. Ambiguous parses produce the same value through a union.

There are $O_G(n^3)$ split and production choices, including the wires needed for binary unions. The start entry represents all positive members of $A$ below $b^n$, each with its unique padded length-$n$ expansion. The wire bound gives $A(b^n-1)=O_G(n^3)$. Taking $n=1+\lfloor\log_b x\rfloor$ proves the assertion.

This argument uses a language of canonical words as its input. If $A$ is specified instead as the numerical image of a context-free language that may require leading zeros, take its left quotient by $0^*$ and intersect with the regular language of positive canonical words before padding. Membership of zero has no effect on the count of positive elements. The Lean theorem applies to Mathlib’s context-free languages and proves both the cubic cutoff bound and convergence to zero. The explicit ternary family attains cubic growth. [General theorem](W69ContextFree.lean) · [Exact example populations](W69CubicDensity.lean) · [Clean-build receipt](receipts/digit-language-clean-build.json)

## Memory required by a one-pass digit recognizer

More generally, suppose a deterministic algorithm reads the $n$ padded digits from left to right and has at most $W_n$ states at each digit position. Its layered graph has at most $bnW_n$ transition edges. Delete paths that cannot reach acceptance. Give the edge reading digit $d$ at position $p$ the shift $d b^{n-1-p}$. Each state describes its attainable suffix contributions as a union of translated sets from its successors. Accepting terminal states supply the singleton zero. The preceding boundary-edge argument now bounds the number of distinct accepted positive integers by $1+bnW_n$. One may include zero as an additional accepted value only if the resulting set is Sidon. Otherwise recognize the positive members directly, or track positivity with one extra bit.

If an infinite Sidon set had positive critical lower density, it would have at least $c b^{n/2}/\sqrt n$ positive elements below $b^n$ for all sufficiently large $n$ and some $c>0$. Its recognizers would need $W_n \ge c' b^{n/2}/n^{3/2}$, even allowing a separate algorithm at each length. Their worst-position memory would therefore have to be at least $(n/2)\log_2 b-(3/2)\log_2 n-O(1)$ bits. This applies to positional single-pass recognition, with no restrictions on the transition functions. It supplies a necessary computational constraint on a possible counterexample.
