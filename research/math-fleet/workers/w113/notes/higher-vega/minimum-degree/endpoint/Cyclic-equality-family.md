# Sparse halves on the entire cyclic equality family at minimum degree one third

Let \(C_k\) be the Cayley graph on \(\mathbb Z/(6k)\) with connection set \(\{\pm k,\ldots,\pm(2k-1)\}\), \(k\ge1\). These are the closed-threshold examples identified after Conjecture 5.3 in Łuczak, Polcyn and Reiher. For every real probability weighting \(w\) with all host neighbourhood masses at least \(1/3\), there is a true half satisfying
\[
             E\le M:=\frac{5-\sqrt{13}}{72}<\frac1{50}.
\]
Consequently every proper finite blow-up of \(C_k\) of minimum degree at least \(n/3\) has a set of \(\lfloor n/2\rfloor\) vertices spanning at most \(M n^2\) edges. The same holds for a spanning subgraph of such a blow-up. All \(k\) use the same constant.

## The complete feasible degree space

Every vertex of \(C_k\) has exactly \(2k\) neighbours. The mean of the \(6k\) weighted neighbourhood masses is therefore exactly \(1/3\), forcing equality in all degree inequalities. If \(a_j=w_{j+k}-w_j\), subtract the neighbourhood equation at \(j\) from that at \(j+1\). Neighbours in the two positive-index intervals are \(j+k,\ldots,j+2k-1\) and \(j+4k+1,\ldots,j+5k\), so the difference gives
\[
              a_{t+3k+1}=-a_t .
\]
Applying this twice, modulo \(6k\), gives \(a_{t+2}=a_t\). For odd \(k\), the shift \(3k+1\) is even, so \(a_t=0\). For even \(k\), all six differences \(a_{t+hk}\), \(0\le h<6\), are equal, while their sum telescopes to zero. Thus in both cases
\[
             w_{r}=w_{k+r}=\cdots=w_{5k+r}=t_r,\qquad
             \sum_{r=0}^{k-1}t_r=1/6 .
\]
Conversely any such weights give weighted degree \(1/3\). This includes zero-mass columns.

Within a residue column \(r\), the six vertices \(ak+r\), \(a=0,\dots,5\), span a cycle in increasing order of \(a\). If \(r<s\), a vertex in block \(a\) of column \(r\) sees the vertices in blocks \(a+1,a+4\) of column \(s\), with block numbers modulo six. These rules follow directly from the connection intervals. They depend only on the relative order of different columns. Removing a column preserves the same rule on the ordered list of remaining columns. Cyclic translation permits any heaviest column to be first.

## Two physical halves

Write \(p=6\max_r t_r\). Combine blocks \(h,h+3\) into class \(h\bmod3\). Each class is independent and has mass \(1/3\). Take all of class zero and fill a mass \(L=1/6\) from class one in increasing column order. In a column of class mass \(u_r=2t_r\), each selected class-one vertex sees exactly one class-zero vertex of mass \(u_r/2\) in its own column, both class-zero vertices of each preceding column, and none in later columns. If \(y\) is the mass taken from the one partially used column of class mass \(u\), completing the square gives its total unordered cost exactly
\[
        L^2/2+y(u-y)/2 .
\]
If no column is partial the second term is zero. When \(p\le1/2\), \(u\le1/6\), so this cost is at most \(5/288\). When \(p\ge1/2\), start at a heaviest column. It supplies the entire extra \(1/6\), giving cost \(p/36\).

The other half takes the three alternating vertices of the heaviest column, of mass \(p/2\), plus a true half of the light columns at their normalized weights. Every vertex of another column sees exactly one of the selected heavy vertices because its two neighbours there are opposite on the six-cycle. Thus the cross cost is exactly \(p(1-p)/12\). If a bound \(M\) holds on the normalized light columns, this construction costs at most
\[
          p(1-p)/12+(1-p)^2M .
\]
A single nonzero column is a weighted six-cycle with an independent half. This starts induction on the number of nonzero columns.

Let \(p_*=(5-\sqrt{13})/2\) and \(M=p_*/36\). We have \(5/288<M\). For \(1/2\le p\le p_*\) the first construction gives \(p/36\le M\). For \(p\ge p_*\) the second construction suffices, because its cost is at most \(M\) if \((1-p)/(12(2-p))\le M\). The left side decreases with \(p\), and equality holds at \(p_*\) by \(p_*^2-5p_*+3=0\). The induction proves the bound. The finite graph conclusion follows by lifting a true half into the fibres and rounding by concave two-vertex transfers.

The standard-library fixture `verify_endpoint_cayley.py` executes the constructions directly on the original cyclic adjacency for 1,092 rational weightings with \(1\le k\le6\). It checks the physical capacity inequalities, exact half mass, all original degree equations, and the radical comparison by squaring with its sign checked. The all-index conclusion follows from the induction.

Source: Tomasz Łuczak, Joanna Polcyn and Christian Reiher, *Strong Brandt–Thomassé Theorems*, section 5 following Conjecture 5.3. [Article](https://doi.org/10.1002/jgt.70117).
