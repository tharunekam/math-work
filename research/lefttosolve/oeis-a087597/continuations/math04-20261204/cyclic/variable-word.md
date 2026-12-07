# A variable-width input family and its exact output

For integers $k\ge3$, put $z=10^k$ and
$$
n_k=1+z+\cdots+z^{k-1},\qquad m_k=n_k(n_k+1)/2.
$$
The input index has $k$ copies of a one digit at gaps of width $k$. Its size and the number of digit groups both grow. It gives a concrete test beyond fixed polynomial-index constructions. Whether an infinite subsequence has triangular output is unresolved here.

In fact, on no infinite subsequence can $n_k=P(10^{h_k})$ for a fixed rational polynomial $P$ and nonnegative integer exponents $h_k$. If such a subsequence existed, let $b>0$ and $d\ge1$ be the leading coefficient and degree. Then
$$
 n_k=10^{k(k-1)}(1+10^{-k}+O(10^{-2k})),\qquad
 P(10^{h_k})=b10^{dh_k}(1+O(10^{-h_k})).
$$
The integer $dh_k-k(k-1)$ is bounded. Pass to a subsequence where it equals $e$. Comparing the limits gives $b10^e=1$. Now $h_k=(k(k-1)+e)/d$, so the second relative error is $o(10^{-k})$, contradicting the first expansion.

The decimal differences for this family can be calculated without squaring the decimal word. For a positive integer $b$, let $C(b)$ be the integer of consecutive differences of the word consisting of a zero, all decimal digits of $b$, and another zero. For $0\le i\le 2k-2$ put
$$
c_i=\begin{cases}i+2&0\le i<k,\\2k-1-i&k\le i\le2k-2.\end{cases}
$$
Expanding $n_k(n_k+1)$ in powers of $z$ gives exactly these coefficients. Then
$$
m_k=1+\sum_{i=1}^{2k-2}5c_i10^{ki-1}.
$$
Since $5c_i\le5(k+1)<10^{k-1}$ for $k\ge3$, each group $5c_i$ has at most $k-1$ digits. Consecutive groups are separated by at least one zero. The lowest such group also has at least one zero between it and the units digit. Each interior group contributes $C(5c_i)10^{ki-2}$ to the difference word. The highest group is a single five and contributes only its lower edge. The bottom single one contributes only its upper edge. Hence
$$
D(m_k)=1+\sum_{i=1}^{2k-3} C(5c_i)\,10^{ki-2}
          +5\cdot10^{k(2k-2)-2}.
$$

The first member already prevents this family from working for every $k\ge3$. At $k=3$, $n_k=1001001$, $m_k=501002001501$, and $D(m_k)=51102201451\equiv4\pmod9$. The triangular residues modulo nine are $0,1,3,6$. The word formula alone supplies no infinite set of successful parameters.
