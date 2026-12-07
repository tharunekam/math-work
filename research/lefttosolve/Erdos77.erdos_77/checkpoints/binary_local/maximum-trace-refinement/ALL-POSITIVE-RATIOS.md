# A uniform consecutive Ramsey ratio through matched binomial tilts

Write $R_k=R(k,k)$, $t=\lfloor k/25\rfloor$ and $k=25t+s$. A term of $(24+1)^k$ gives $\binom{k}{t}24^{k-t}\le25^k$, and a term of $(25+1)^{k+t}$ gives $\binom{k+t}{t}25^k\le26^{k+t}$. Multiplying and canceling the middle power gives
\[
\binom{k}{t}\binom{k+t}{t}24^{k-t}\le26^{k+t}.
\]
For every $t\ge5$ and $s\ge0$,
\[
8\,26^{52t+2s}\le 2^{25t+s}24^{48t+2s}.
\]
The Lean kernel checks this from $8(26^{52})^5\le(2^{25}24^{48})^5$, $26^{52}\le2^{25}24^{48}$ and $26^2\le2\cdot24^2$. Squaring the first inequality and canceling $24^{2(k-t)}$ now bounds the binomial product by $2^{\lfloor(k-2)/2\rfloor}$ for every $k\ge125$.

For $k<25$ the product equals one. For each remaining interval, the binomial product is bounded at the right endpoint and the exponential quantity is bounded below at the left endpoint. The five intervals are $[25,39]$, $[40,49]$, $[50,74]$, $[75,99]$ and $[100,124]$. Their trace widths are $1,1,2,3,4$ respectively. The direct finite expressions use the ascending factorial formula.

The Erdős lower bound on $R_k$ and the maximum-clique trace argument yield an upper bound $27(R_k-1)$ for both color degrees in each graph avoiding a monochromatic $K_{k+1}$ when $k\ge2$. The mixed-neighborhood degree-product inequality then gives $26R_{k+1}\le729R_k$. At $k=1$ the elementary binomial Ramsey bound gives $R_2\le 2$. This is a uniform explicit refinement of the qualitative dense graph vertex-deletion theory of Conlon, Fox and Sudakov. [Wigderson, *Ramsey numbers upon vertex deletion*](https://n.ethz.ch/~ywigderson/math/publications/VertexDeleted.pdf).

The two large-block arithmetic declarations passed Lean 4.33.1 with warnings as errors, exit zero in 18.787 seconds, and only `propext` and `Quot.sound`. The graph-composition source and its five small-interval certificates await their independent native evidence. The separately verified factor-68 theorem is recorded in research PR #395.
