# Uniform relative-density transplantation fails for arbitrary tails

There exist absolute C and examples of arbitrarily large finite B₃ prefixes P of size m and infinite B₃ sets T for which every S⊂T with P∪S still B₃ satisfies
\[
         \limsup_{x\to\infty}\frac{|S\cap[0,x]|}{|T\cap[0,x]|}
         \le C m^{-1/6}.
\]
The examples T are lacunary. They show that dependence on the prefix size in a theorem applying to *every* given T cannot be removed. They give no counterexample to bounded-cost grafting under an additional critical-density hypothesis on T.

## A graph of tagged pairs

On vertices 1,...,n color each undirected loopless edge ij by i+j. For each i let y_i=8^i, choose H=8^(n+2), and for every edge of a simple graph G define
\[
                       p_{ij}=H8^{i+j}+y_i+y_j.
\]
Equality between two sums of three p-values implies equality of the endpoint-degree multisets and of the edge-color multisets. Indeed the lower part of either sum is at most 6·8^n<H and its base-eight digits encode endpoint degrees. The upper base-eight digits encode edge-color counts.

Cancel common edges in two purportedly distinct triples. Color the remaining edges red and blue according to side, with multiplicities. Equal vertex degrees give equal numbers of red and blue half-edges at each vertex. Pair opposite-colored half-edges at each vertex to partition the resulting edges into even closed alternating trails. No length-two trail is possible: it would use the same underlying edge on both sides. At most six edge occurrences remain, so there is just one trail, of length four or six. On a length-four alternating trail each red edge shares a vertex with both blue edges. An edge of the same sum-color sharing a vertex would be the same edge, contrary to cancellation. Thus equality of color multisets rules out a four-trail.

On a six-trail the only possible blue partner of the same color as a red edge is its opposite edge, since its other two blue neighbors share vertices with it. In cyclic order (a,b,c,d,e,f) this forces
\[
                d=a+t,\quad e=b-t,\quad f=c+t .
\]
The case t=0 would repeat underlying edges across opposite colors. For t≠0, the six vertices are distinct: repetition at distance one is a loop, at distance two is an immediate alternating backtrack, and at distance three would force t=0. Thus it suffices to delete all the indicated simple six-cycles to make the p-values B₃. There are at most 2n⁴ ordered candidate cycles since a,b,c,t determine the six vertices.

## Many induced edges survive deletion

Choose each candidate edge independently with probability n^(-1/2)/4. The expected number of forbidden six-cycles is at most 2n⁴(n^(-1/2)/4)^6=n/2048. With probability at least 1−1/2048 there are at most n such cycles. The expected total edge count is below n^(3/2)/8, so the probability of more than n^(3/2) edges is at most 1/8.

Let r=ceil(16 n^(3/4)). For sufficiently large n every fixed r-set spans a binomial number of edges with mean at least 16n. The Chernoff lower-tail bound makes the probability of at most 4n edges ≤exp(−9·16n/32), which remains o(1) after a union bound over at most 2^n sets. Thus the three conditions occur together. Delete at most one edge for every original forbidden cycle to obtain G. It has m≤n^(3/2) edges, and every r-set still spans more than 2n edges. In particular m→∞ with n. The set P of its p-values is B₃ by the first part; translate P to have minimum zero. Its ordinary differences are unchanged.

## Repeating the obstruction in an infinite B₃ set

Use blocks of n elements of the form t_i=R+Li+y_i. Write Y=8^n. All ordinary differences within the union of blocks will exceed 2Y. If the preceding blocks have maximum A (take A=0 initially), choose L>3A+4Y and then R>3(A+nL+Y)+max P. This makes a new block larger than all preceding terms, with all new positive differences greater than 2Y. In equal three-term sums the number of new terms agrees: after subtraction of kR, the nonnegative remainder for a triple with k new terms is at most 3(A+nL+Y)<R.

With one new term on both sides, differing indices produce a difference of magnitude at least L−Y>2A, beyond the range of old pair-sum differences. With two new terms on both sides, unequal index sums give a difference of magnitude at least L−2Y>A. Equal index sums leave a residual difference at most 2Y, so the ordinary old terms must coincide. Then the Sidon property of the y_i identifies the two new indices. With three new terms, equality first forces equal index sums since L>3Y and then forces equal y-triple sums, which identify the three indices by base-eight uniqueness. The other equalities cancel or lie in earlier blocks. This proves the full union T is B₃.

For two distinct edges ij,kl of equal color, the corresponding pair sums in any one block have difference y_i+y_j−y_k−y_l, exactly p_ij−p_kl. If all endpoints of both edges are retained, then t_i+t_j+p_kl=t_k+t_l+p_ij is a forbidden collision in P∪S. Thus the retained vertices span at most one edge per color and at most 2n edges in total. Fewer than r vertices can be retained in each block. The blocks have common finite size n, so the upper relative density in T is at most r/n=O(n^(−1/4))=O(m^(−1/6)). The final step uses m≤n^(3/2).
