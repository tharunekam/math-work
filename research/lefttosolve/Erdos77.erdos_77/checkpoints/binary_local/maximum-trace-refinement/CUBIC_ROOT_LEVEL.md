# Fractional width at normalized level three

For $k\ge117$ and $D=R(k,k)-1\ge3^k$, the proposed finite implication is $14 R(k+1,k+1)\le81R(k,k)$. Its contrapositive says that a larger jump must start at $R(k,k)\le3^k$.

Choose $t=\lfloor2k/9\rfloor$ and the integer trace weight $3$. The low-trace count obeys $L3^{2(k-t)}\le4^{2k}=16^k$. To prove $2(t+1)L\le D$, it is enough that $2(t+1)16^k\le3^{k+2(k-t)}$. Write $k=9n+r$ with $0\le r<9$. The integer block factor compares $P=3^{23}$ and $Q=16^9$. For $n\ge13$, $4(n+1)Q^n\le P^n$ by induction, and $16^r\le3^{3r-2\lfloor2r/9\rfloor}$ in all nine cases. The base $n=12$ misses this particular reserve. The clique contribution fits because $2k(k+1)\le3^k$ for $k\ge4$.

The resulting inequality $(t+1)(L+k)\le D$, plus the large-trace incidence bound, gives $2d(v)\le9D$ in each color. The mixed-neighborhood rectangle then gives the coefficient $9^2/[2(9-2)]=81/14$. These arithmetic witnesses were evaluated independently; the exact Lean sources and their native status are tracked separately.