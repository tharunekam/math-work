# Sparse halves for high outer mass under the joint cover bound

Let a maximal triangle-free graph have a tight six-slot witness, positive weights summing to one, and minimum weighted degree at least one third. Order the matching outer class masses as $a\le b\le c$ and put $s=a+b+c$ and $h=1/3-s$. If $s\ge3/8$ and the [joint cover bound](Diagonal-cover-recentering.md) holds, the unordered energy of some half is at most $491/24576<1/50$. This includes every case with at least two active diagonals. The sole possible remaining configuration admits the explicit diagonal-free re-centering in that theorem. With ordinary unit vertex weights the usual two-coordinate concavity argument gives $\lfloor n/2\rfloor$ vertices at the same numerical edge bound times $n^2$.

Let $m_a,m_b,m_c$ be the diagonal cover weights. Their sum is at most $a+h$. Write $X_a,X_b,X_c$ for the inner phases, with masses $a+h,b+h,c+h$. A whole parity side of the outer shell is independent and has mass $s$. It needs an additional $r=1/2-s$ mass.

If $c\le1/6$, take all of $X_a$ and $1/6-a$ from $X_b$. This fits because $c\le1/6$. Charging all compatible pairs gives the upper bound
$$ Q_0=\frac{1/3-c}{6}-ab. $$
For an alternative take all of $X_b,A_a,A_c,B_c$ and $1/6-c$ uniformly from $B_a$. The first three classes total $1/3$. The matching edges cost at most $c m_c+(1/6-c)m_a\le c(a+h)$. The off-diagonal pairs cost $ac+c(1/6-c)$. The total bound is
$$ Q_1=c(2a+h+1/6-c). $$
Here $c\ge s/3\ge1/8$, so $1/6-c\le c$. Also $a+c=s-b\ge1/6$.

If $c>1/6$, there is no edge between $X_a$ and $X_b$. Its two endpoints could miss at most $x_a+x_b$ in the remaining phase, whereas their nonneighbors must cover the whole $X_c$, of greater mass. Take all $X_a,X_b$ and $c-1/6$ from $X_c$ in addition to an outer parity side. Its energy is bounded by
$$ Q_0=a(a+h)+b(b+h)+(s+2h)(c-1/6). $$
Alternatively take $X_b,A_a,A_c$ and a fraction of $B_c$ of mass $1/6$. The only costs are at most $a/6$ to $A_a$ and $m_c/6$ to $A_c$, giving
$$ Q_1=(2a+h)/6. $$

In each case the sorted, feasible parameter domain with $3/8\le s\le1/2$ is a tetrahedron. The [exact checker](verify_high_mass_halves.py) enumerates its four rational vertices from the inequalities. It bisects the longest edge until one fixed policy has strictly subthreshold quadratic Bernstein coefficients on the whole subregion. The two certificates have 6 and 32 leaves; the two maximum certified physical energies are $91/4608$ and $491/24576$. At the common face $c=1/6$ the first pair of policies applies; the use of the closure in checking the second polynomial formula imposes no edge deletion on an actual graph at that face. [Complete terminal policies and exact fractions](high-mass-halves.json)

## A stronger bound in a separate low-mass heavy-phase range

If $c>1/6$ and $s\le1/4$, then the physical graph has a half of energy at most $5/288$ regardless of the cover inequality. The other inner phases form an independent set of mass $D=x_a+x_b$. Those phases and $A_c$ are independent, with mass $1/2-\delta$, where $\delta=s-1/6\le h$. Write $d$ for the density of $A_c$–$B_c$. Filling uniformly with $\delta$ of $B_c$ costs $\delta c d$. Alternatively choose a vertex of $B_c$ with at least $cd$ mass of neighbors in $A_c$. Its $X_c$ neighborhood has mass at least $h$, since its local degree into $A_c\cup X_c$ must be at least $x_c$. Choose the remaining $\delta$ from this neighborhood. The cost is at most $\delta(D+c(1-d))$ by triangle-freeness. The smaller of the two costs is at most their mean, namely
$$
  \frac12(s-1/6)(2/3-s)\le5/288.
$$
The final polynomial increases up to $s=1/4$ on the stated interval.
