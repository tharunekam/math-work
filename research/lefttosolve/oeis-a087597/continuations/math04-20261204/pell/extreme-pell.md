# The extremal digit ratio and its fixed Pell direction

For a positive integer \(m\) with last digit \(a\), put \(F(m)=33m-70D(m)\) and
\[
 (h_0,\ldots,h_9)=(40,33,66,99,132,165,178,141,104,67).
\]
Then \(F(m)\ge h_a\). For a single nonzero digit, \(F(a)=33a\ge h_a\). Appending a digit \(b\) gives
\[
 F(10m+b)-h_b=10(F(m)-h_a)+K(a,b),\quad
 K(a,b)=10h_a+33b-70|a-b|-h_b.
\]
The 100 entries \(K(a,b)\) are nonnegative by substitution. Their only zero entries are \(a=0,1\) with \(b=6,7,8,9\), and \((a,b)=(9,0)\). The minimum for each input digit in the order 0 to 9 is \(0,0,400,740,1000,1260,1320,880,440,0\) as computed directly from the displayed recurrence. The decimal prefixes of the infinite word \(190909\cdots\) realize bounded \(F\), giving the sharp limiting upper ratio \(D(m)/m\le33/70\).

For fixed \(H\), once the nonnegative slack \(F(m)-h_a\) first becomes positive, every subsequent digit multiplies it by at least ten. Words with \(F(m)\le H\) therefore have a suffix of bounded length following that first positive slack. Before then, they follow zero transitions. An unbounded zero-transition prefix must start at 1, go to 9 and then follow the sole cycle \(9,0,9,0,\ldots\), with possibly one final exit digit. Hence all words satisfying the bound lie in a finite union of isolated words and one-growing-run templates with a fixed prefix and suffix. The single-run corollary of the [sparse-exponent lemma](sparse-exponents.md) implies there are only finitely many triangular \(m\) among them.

For a pair of triangles \(8m+1=x^2\), \(8D(m)+1=y^2\), this proves finiteness on every fixed affine Pell relation \(33x^2-70y^2=C\), since this quantity is \(8F(m)-37\). It says nothing decisive for other Pell slopes or an unbounded offset.
