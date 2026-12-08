# Communication required to recognize a Sidon set

Let $U,B\ge1$. Write each integer in $[0,UB)$ uniquely as $Bu+v$, with $0\le u<U$ and $0\le v<B$. Suppose the represented set is Sidon and let $M$ be its cardinality. Every cover of its membership matrix by $t$ all-one rectangles satisfies

$$M^2\le t\bigl(M+2(U-1)+2(B-1)\bigr).$$

The bound applies to accepting transcripts of a deterministic communication protocol and to rectangles in a nondeterministic one-cover. One party receives $u$ and the other receives $v$.

## Proof

A rectangle containing two distinct rows and columns cannot consist entirely of ones. Its four integers would have equal crossing sums. Thus each nonempty rectangle lies in a row or a column. Replace it by the full occupied star in that row or column. Discard repetitions and assign each of the $M$ occupied cells to one of the remaining stars. Write $s_i$ for the resulting class sizes, padding by zeros through $t$ if necessary.

Pairs assigned to a row have positive differences in $[1,B-1]$. Over all rows no positive difference can occur twice. Indeed, a positive difference $a-b=c-d$ gives $a+d=c+b$, and the Sidon property with $a>b$ and $c>d$ forces $a=c$ and $b=d$. Pairs assigned to columns have positive differences of the form $Bj$ with $1\le j<U$. Again none is repeated. Consequently

$$\sum_i {s_i\choose 2} \le (B-1)+(U-1).$$

Since $\sum_i s_i=M$, Cauchy–Schwarz gives $M^2\le t\sum_i s_i^2=t(M+2\sum_i {s_i\choose 2})$. The empty set satisfies the same inequality directly.

## Consequences for dense Sidon sets

Take $U=B=b^m$, $N=b^{2m}$, and suppose $M=N^{1/2-o(1)}$. Then the cover number is at least $N^{1/2-o(1)}$. Every exact deterministic communication protocol has worst-case cost at least $(1/2-o(1))\log_2N$. The base-two logarithm of the one-cover number gives the same lower bound for nondeterministic membership certificates in the usual communication-complexity convention. Sending the high half of the digits uses $(1/2)\log_2 N+O(1)$ bits.

If a width-$W$ deterministic machine scans all digits from most to least significant on each of $p$ passes, the two parties simulate it by sending its state at each crossing. There are $2p-1$ crossings. An accepting transcript is specified by their states, giving at most $W^{2p-1}$ rectangles. Thus $(2p-1)\log_2 W\ge (1/2-o(1))\log_2N$. This statement uses the usual left-to-right order. The separate one-pass edge injection allows any fixed order of the digit positions.

The finite inequality applies to every Sidon set in the given interval. The included exhaustive replay checks both difference budgets and computes minimum vertex cover and maximum matching independently for every Sidon subset of the indicated finite intervals. The Lean declarations in this directory verify the one-pass injection and its realization by a concrete digit machine. The star-cover inequality has the mathematical proof above.
