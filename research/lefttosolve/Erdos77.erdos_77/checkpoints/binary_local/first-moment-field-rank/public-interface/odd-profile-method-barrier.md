# Why the mixed-fiber and lopsided tests stop at odd binary rank k−3

For odd $k\ge7$, excluding binary rank $k-3$ by the nonalternating even-dimensional profile count would require a Ramsey-avoiding graph at order
\[
 n=(3k-5)(2^{(k-5)/2}+1)+1.
\]
The lopsided criterion $e[\binom{k}{2}\binom{n-2}{k-2}+1]\le2^{\binom{k}{2}}$ fails at this order for every such $k$.

Set $h=k-2$ and $K=k(k-1)/2$. The first four binomial terms give $(1+1/h)^{h+1}\ge8/3$ for every positive integer $h$. Induction starting at $8\le9$ gives
\[
  8^h h!\le3h(3h)^h .
\]
Also $n-h-1\ge3h\,2^{(k-5)/2}$. The product expression for the binomial coefficient gives
\[
 h!\binom{n-2}{h} \ge (3h)^h2^{h(k-5)/2}.
\]
Since $3h\le K$ and $K=h(k-5)/2+3h+1$, the two inequalities imply $2^K\le2K\binom{n-2}h$. Multiplication by $e>2$ proves strict failure of the sufficient condition. At $k=5$ the dimension-two case instead needs $n=13$, where $K=10$ and $\binom{11}3=165$ give the same conclusion directly.

For comparison, Stirling's formula gives leading ratio $3e/8$ between the required odd order and the optimal order from the lopsided sufficient condition. The even-order ratio is $e/(2\sqrt 2)$. The elementary proof above establishes the odd obstruction at every index from 7. This is a barrier for the specified bound on the lopsided event degree and the specified mixed-fiber bound. It leaves other existence arguments and improvements to the geometric count open.

The two Lean files target the factorial estimate, binomial comparison and real strict failure. Their stock 4.33.1 gate is pending. The mixed-fiber construction and external finite-field result are separately credited in the binary-rank research packet.
