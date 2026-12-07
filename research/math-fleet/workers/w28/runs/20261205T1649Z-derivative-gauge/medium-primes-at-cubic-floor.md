# Medium primes just above the minimum predecessor cubic energy

Let $0\le v<1/2$ be fixed. Consider positive child labels $m=np$ with $p=P^+(m)\le H^v$ and $H<T_m\le2H$. Assume finite upper density at the interior centre $x$. Write

$$
L=\log H,\qquad \ell=\log L,\qquad r_0=1-v,\qquad
B(n)=\frac{1}{L\ell^2}\sum_{q\mid n}(\log q)^3,\qquad
F(t)=t\log t-t.
$$

There exists $\eta>0$ depending only on $v$ such that the number of these labels satisfying

$$
B(n)\le r_0+\frac{2}{\ell}\{F(r_0)+\eta\}
$$

is bounded independently of $H$. There is no upper cutoff on the individual predecessor primes besides $q<p$. At a finite positive derivative their cumulative child potential is $o(\log\log X)$ through $X$. At a rational centre their total positive child potential is finite. For $v=1/4$, one may take $\eta=1/200$.

**Proof.** Write $r=L^{-1}\log n$. The single-cylinder upper-density bound gives $np\gg_x H/L$, hence $r\ge r_0-O_x(\ell/L)$. On a strictly positive shell at a rational $x=A/D$ one has $np\ge H/D$ directly. Put

$$
J(n)=\frac1L\sum_{q\mid n}(\log q)\log(q/L).
$$

Expanding $\log q=\ell+\log(q/L)$ twice yields

$$
B(n)=r+\frac{2J(n)}{\ell}+
\frac{1}{L\ell^2}\sum_{q\mid n}(\log q)\log^2(q/L).
$$

For every fixed $a>0$, the prime number theorem and partial summation give

$$
\frac{1}{L}\sum_{q\le aL}(\log q)\log(q/(aL))
=-\frac1L\int_2^{aL}\frac{\vartheta(t)}t\,dt
=-a+o(1).
$$

In particular $J(n)\ge-1+o(1)$ uniformly by retaining every negative term at $a=1$. The displayed energy cutoff implies $r\le r_0+O(1/\ell)$, so $r\to r_0$ uniformly. Moreover $J(n)\le F(r_0)+\eta+o(1)$, since the upper bound obtained from the square expansion contains the additional term $\tfrac12\ell(r_0-r)\le O(\ell^2/L)$.

Fix $r_0<\kappa<2r_0^2$, possible since $r_0>1/2$. Let $z=L^{-1}\sum_{q\mid n,\ q>\kappa L}\log q$. The negative terms below $r_0L$, all retained in a lower bound, cost at most $r_0+o(1)$. Each prime above $\kappa L$ gives an extra factor $\log(\kappa/r_0)$ in the normalized sum for $J$. Consequently

$$
J(n)\ge r\log r_0-r_0+z\log(\kappa/r_0)+o(1)
       =F(r_0)+z\log(\kappa/r_0)+o(1).
$$

Choose $z_*>0$ with $v+z_*<1/2$ and $\kappa<2(1-v-z_*)^2$, then choose $0<\eta<z_*\log(\kappa/r_0)$. The two inequalities show $z<z_*$ for all sufficiently large $H$. Thus the product of every prime of the complete child above $\kappa L$, including its last prime if present there, is at most $H^{v+z_*}$. The bounded-list theorem in [the rough-product note](rough-product-bounded-lists.md) now gives the stated count and potential bounds. At $v=1/4$, use $\kappa=1$, $z_*=1/40$ and $\log(4/3)>1/4$.

This is a positive interval above the second-order arithmetic lower bound: for every candidate with $r\ge r_0-O(\ell/L)$ the same negative-term argument gives $B(n)\ge r_0+2F(r_0)/\ell-o(1/\ell)$. The estimate follows by using $a=r_0$ and dropping the nonnegative square in the expansion. It excludes arbitrary distributions of medium predecessor primes in that range. It leaves cubic energies above it, including most of the previously identified low-cubic sector, open.
