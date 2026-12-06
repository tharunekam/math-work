# A strict sparse-half bound for the undeleted index-two Vega host

For every probability vector \(w\) on the thirteen original vertices with \(Aw\ge\mathbf{1}/3\), a physical subweight \(x\le w\) of mass \(1/2\) has undirected cost
\[
 \tfrac12 x^{\mathsf T} A x\ \le\ \frac{4317601}{216000000}
 =\frac1{50}-\frac{2399}{216000000}.
\]

Express \(w=\sum_i\lambda_i w_i\) in the 27 vertices of the closed degree polytope. For an order \(o\) on the original 13 labels let \(x_{o,i}\) greedily fill \(w_i\)'s coordinates to total mass \(1/2\). Then \(x_o=\sum_i\lambda_i x_{o,i}\) is a true half of \(w\). First draw corner \(a\) with probabilities \(\lambda_a\), then draw order \(o\) from the recorded rational distribution \(p_{a,o}\). Its mean unordered cost is
\[
 \sum_{a,b,c}\lambda_a\lambda_b\lambda_c
 \sum_o p_{a,o}\,\tfrac12 x_{o,b}^{\mathsf T} A x_{o,c}.
\]
Group ordered triples by their multiset. The resulting coefficient for each multiset is the mean of the three choices of which occurrence conditions the order. This counting remains valid when labels repeat. The average is thus a convex combination of 3,654 rational cubic controls. A physical half realizes cost no greater than the average.

The verifier rederives the vertices from the original adjacency rows and \(1/3\) degree threshold using the exact vertex enumerator from the minimum-degree theorem. It recreates every physical half in units \(1/180\), checks each distribution and computes the largest coefficient with integers. The maximum is attained by the unordered corner multiset \((13,20,25)\). There are 305 positive conditional entries, using 98 distinct orders. The bound is an upper certificate for the whole degree polytope.

Run **python3 -S verify_conditioned.py conditional-0.json** in this directory. The included receipt gives the source and packet hashes; SciPy is unnecessary for replay.
