# Independent review: a finite test for each matching rank

I reviewed `uniform-quadratic-rectangles.md` at SHA-256
`dccc7dd70eded20b1aae53690c9f25b8fb5dac634e55b75d641f0d0e0fb414b5`.
This review concerns an ordinary mathematical proof. The threshold theorem
does not yet have a Lean checker receipt.

**Consequence.** For each fixed integer rank $k\ge2$, the full open-disk claim for
all rectangular exponential boards at that rank is equivalent to its finitely
many instances indexed by $k\le m\le n<10k^2$. The number of pairs is at most
$(10k^2-k)(10k^2-k+1)/2$. The derived bound does not make the set of ranks
finite. It gives an exact terminating test, including in the presence of a
boundary zero: form the rational endpoint of the matching recurrence and
clear denominators. Its denominator is nonzero on the open unit disk. Test
the real polynomial feasibility problem $\Re P(x+iy)=\Im P(x+iy)=0,\;x^2+y^2<1$ over the real closed field of real numbers. All coefficients are
rational. This test decides the claim for the selected rank; it need not be
computationally attractive at large ranks.

**Checks on the threshold argument.** Starting with the normalized death-count
recurrence in `queue-cayley.md`, multiply by $x_j$ and divide by
$\binom jd$. Pascal's identities yield respectively $1-d/j$ and $d/m$ as the
two coefficients on the right. For a moment sequence $q$, interpret the
translation at $p_j$ as applying the linear functional with moments $q_l$
to $(X-p_j)^d$. The translated $lq_l$ term becomes
$d(t_d+p_jt_{d-1})$; the translated $lq_{l-1}$ becomes $dt_{d-1}$.
Thus the left derivative terms cancel when $p_j=\eta_j/\gamma_j$.
The previous row gives the additional term $-d p_j s_{d-1}/j$.
At $d=j$ its unknown degree-$j$ moment has coefficient zero. Only the
existing degree-$(j-1)$ moment needs a bound.

For $0\le\beta\le a\le1$, the squared disk-ratio at $u=e^{it}$ is
$(1+a^2-2a\cos t)/(1+\beta^2-2\beta\cos t)$. Its derivative in
$\cos t$ has the sign of $(\beta-a)(1-a\beta)$, so its maximum is at
$-1$. The only removable exception, $a=\beta=1$, has ratio one inside
the disk. Since $\beta\ge a(1-d/j)$, the resulting binomial-induction
slack is at least $(1/2-k/m)d/j$.

For the moving center, on $s\in[b+1,b+k]$ the derivative of
$s/(c-s)$ has modulus at most $|c|/(|c|-n)^2$, since $|c|>n$.
Summing increments costs at most $k$ times this bound. With cutoff
$|u|=2/3$, the large-parameter coefficient is at most $16740/2527<20/3$
for $k\ge3$, and $28660/4107<7$ for $k=2$. The final tail bound is
at most $e^{2/3}-1<1$, or at most $329/400<1$, respectively. In this
orientation $m>k$, so the no-death contribution divided out in the proof
never vanishes. The other orientation follows by transposing the actual board.
