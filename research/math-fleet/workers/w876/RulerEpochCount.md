# Counting in consecutive chunks of a quadratic ruler

Let $B=2^J$, let $M$ marks precede row $J$, and put $R(u)=2qu+(u^2\bmod q)$ for $0\le u<q$. In each row starting at $2^j$, use the consecutive labels beginning at $u$ whose offsets $R(w)-R(u)$ fit the row. The next row starts from the last fitted label. Suppose at most $b$ terminal rows contain marks up to and including the first occurrence of the last label.

At any cutoff $k\ge B$ before that first occurrence,
$$2qA(k)\ge 2qM + (k-B+1) - b(q-1).$$
To see this, split $[B,k]$ into its completed rows and the current partial row. In each piece of length $\ell$ let $u$ be the first label and $n$ the number of marks in the piece. The next label $u+n$ exists and is beyond the piece. Thus
$$\ell\le R(u+n)-R(u)\le 2qn+q-1.$$
The lengths sum to $k-B+1$ and the row counts sum to $A(k)-M$.

Consequently, for any real $L>0$, the single numerical condition
$$L^2\big(2qM-B-bq\big)\ge q^2$$
implies $A(k)^2 L^2\ge k$ throughout that range. Indeed $2qA(k)\ge k+q^2/L^2\ge2q\sqrt{k}/L$. In particular, this proves the H1 count at every such cutoff with $1+\lfloor\log_2 k\rfloor\ge L$. If the old row diameters are smaller than $q+1$, all old differences are also disjoint from the terminal positive distances.

For the instance in RulerEpoch.md, the first label is 0 in row 35 and label $q-1$ is reached in row 50. Thus $b=16$, $M=10{,}219$, $B=2^{35}$ and $q=27{,}511{,}871$. At $L=38$ the exact excess
$$38^2\big(2q(M-8)-B\big)-q^2=4{,}789{,}180{,}163{,}495$$
is positive. The resulting bound covers every cutoff from $2^{37}$ until the last label occurs. In rows 35 and 36 the old count alone suffices, since $36^2M^2=135{,}338{,}637{,}456>2^{36}-1$ and $37^2M^2=142{,}961{,}878{,}609>2^{37}-1$.

At and after exhaustion there are at least $M+q$ marks. Through row 59 the factor $1+\lfloor\log_2 k\rfloor$ is at least 51 on this part of the set, and $51^2(M+q)^2=1{,}970{,}167{,}604{,}155{,}028{,}100>2^{60}-1$. In row 60, $61^2(M+q)^2=2{,}818{,}528{,}894{,}679{,}300{,}100>2^{61}-1$. At the first integer of row 61 the count becomes $27{,}522{,}116$. Its product with 62, squared, gives the final cutoff $2{,}911{,}702{,}644{,}887{,}500{,}864$. This establishes the terminal counting calculation independently of the per-row convex check and the optional full breakpoint enumeration.
