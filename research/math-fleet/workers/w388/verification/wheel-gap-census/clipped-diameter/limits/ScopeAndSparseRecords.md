# What the exact local transfer can guarantee globally

Write \(H(k)\) for the minimum diameter of an admissible \(k\)-tuple and \(D_x(k)\) for the minimum imposing only primes through \(x\). The previous note proved on paper that \(m\) fresh primes can extend the true maximal interval by \(D_x(m+1)\) using one prime per old survivor. The corresponding canonical Lean gate is recorded separately. Here we determine the global growth obtainable from those guarantees alone.

## One-sided intervals

Let \(B(z)\) be the largest sum of these guaranteed increments across consecutive cutoff intervals ending at \(z\), starting at a fixed bounded cutoff or zero. Each summand may use any distinct primes in its own interval. Primes can be skipped; skipped primes can still serve as old rows in later stages. Put \(n=\pi(z)\). For sufficiently large \(z\),
\[
 H\big(n-\pi(n+1)+1\big)\ \le B(z)\le H(n+1).
\]
Indeed, \(D_x(k)\le H(k)\). Splitting any admissible \((a+b+1)\)-tuple at its middle indexed point gives \(H(a+b+1)\ge H(a+1)+H(b+1)\). Thus the sum from all blocks is at most \(H(\sum m_i+1)\le H(n+1)\), with no restriction on the partition. For the other bound skip primes through \(n+1\) and use all remaining primes in one block. Its desired tuple cardinality is at most the old cutoff, so \(D_{n+1}=H\) at that cardinality.

Consequently the lower and upper limits of \(B(z)/z\) are, respectively, the lower and upper limits of \(H(k+1)/(k\log k)\). Here \(n\sim z/\log z\), and \(n-\pi(n+1)\sim n\). The maps \(n\mapsto n-\pi(n+1)\) and \(z\mapsto\pi(z)\) each take every sufficiently large integer, because their increments are zero or one. These facts give both limits without assuming that \(H\) varies smoothly on short ranges. The classical sieve lower bound \(H(k)\ge(\tfrac12-o(1))k\log k\) and the elementary upper \(H(k)\le(1+o(1))k\log k\) then give \(B(z)=\Theta(z)\). For the upper bound take \(k\) primes exceeding \(k\); they automatically omit zero at small primes, and their diameter has the stated bound by PNT. The attached Lean source derives the per-partition finite upper estimate from the exact threshold. The asymptotic deductions here are paper arguments. [Polymath, *Variants of the Selberg sieve*, §10](https://doi.org/10.1186/s40687-014-0012-7)

The actual \(Y(z)/z\) diverges by the classical lower bounds. The 2026 tilted covering theorem gives \(Y(z)\gg z\log z/\log_3 z\), where \(\log_3 z=\log\log\log z\). The manuscript credits GPT 5.6 Sol; DottedCalculator posted the original paper in August 2026. The separate public Lean theorem \(\texttt{Erdos4.Tilted.covering_theorem}\) states this same **covering** conclusion for the maximum using primes up to a real frontier, independently of its subsequent prime-gap corollary. Its \(\texttt{boundedCover_iff_residues}\) identifies the cover with the congruence predicate in the question. The formalization is pinned at Lean 4.33.0 and Mathlib db584cd6, whereas the present OMA project uses Lean 4.33.1 and Mathlib 0df444a3. This citation records prior work and its exact scope; it supplies no new cross-toolchain kernel receipt. The classical FGKMT covering theorem already suffices to separate \(Y(z)\) from \(B(z)\). [Original tilted-cover paper](https://github.com/DottedCalculator/ai-math/blob/0d80ce3de4bac2987e827bc88222aad48bf67386/Erdos_4_GPT_5.6_Sol.pdf) · [Lean covering theorem](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos4Tilted.lean) · [Exact maximum and congruence equivalence](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos4/TiltedMaxima.lean) · [Ford, Green, Konyagin, Maynard and Tao, *Long gaps between primes*](https://arxiv.org/abs/1412.5029)

## A bounded record of the old phase

An old profile specifies one forbidden residue for each prime through \(x\). A site survives if it avoids every such residue. Suppose some feasible record tells us that the sites in \(D\) survive and the sites in \(T\) are covered. Their integer coordinates are arbitrary. Fix a menu of \(r\) starting positions and orientations. Each arm permits a consecutive interval of any chosen length extending in its orientation. We count survivor charges with multiplicity across arms. In particular the theorem applies directly to disjoint extensions such as two outer flanks of one old interval.

For fixed \(\epsilon>0,A>0\), let
\[
 s=|D|\le(1-\epsilon)\log m/\log\log m,\qquad
 b=|T|=o(\log m),\qquad 1\le r\le(\log m)^A.
\]
There is an old profile respecting the full record for which **every** selection of arm lengths with a total of at most \(m\) old survivors satisfies
\[
                       \sum_j L_j\le (e^\gamma+o(1))m\log m .
\]
The estimate is uniform in the coordinates and cutoff \(x\). Feasibility refers to the recorded sites only. A chosen profile need not cover the entire original maximizing interval. This distinction specifies exactly what information a universal local guarantee may use.

Take one witnessing prime and its existing forbidden residue per site of \(T\) from a feasible assignment, giving a set \(F\) of at most \(b\) fixed rows. Put \(y=s+r(m+1)+1\). Independently randomize all other rows in the set \(R\) of primes at most \(\min(x,y)\) outside \(F\). Denote the products of \(1-1/p\) over the two sets by \(\theta_F,\theta_R\), and set \(\rho=\theta_F\theta_R\). We have \(\rho\ge(1-o(1))e^{-\gamma}/\log y\): the small rows are a subset of the primes through \(y\), and the at most \(b\) additional fixed primes beyond \(y\) reduce the product by a factor at worst \(1-b/y\).

For an interval \(J\) of length \(h\), let \(X(J)\) count sites surviving both groups. Inclusion–exclusion over the fixed rows gives
\[
 |\mathbb EX(J)-h\rho|\le 2^b\theta_R,\qquad
             \operatorname{Var} X(J)\le4^b h\theta_R .
\]
For the variance, each of at most \(2^b\) terms counts the random survivors on an arithmetic progression of length at most \(h\) and step coprime to all random primes. Scaling by this step leaves the random rows independent and uniform. A consecutive interval of length \(t\) in this random wheel has variance at most \(t\theta_R\). The \(L^2\) triangle inequality yields the stated variance even though the progressions are correlated. The last basic random-wheel bound follows by expanding the two-point density as a nonnegative combination of indicators \(1_{d\mid i-j}\); within \(t\) consecutive integers the pair count for modulus \(d\) exceeds \(t^2/d\) by at most \(t\). See the prior derivation, and Brunel’s recorded variance theorem. [PhaseScale.md](../../increment-continuation/PhaseScale.md) · [Brunel, variance calculation and use](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L1969-L2014)

The event \(E\) that all \(D\) survive has probability at least \(\exp[-s\log\log y-O(s)]\), with probability one if \(s=0\). Feasibility ensures a positive local factor at each prime. For \(p\le2s\) bound the factor below by \(1/p\), costing \(O(s)\) in its negative logarithm. For larger primes use \(-\log(1-s/p)\le s/p+O(s^2/p^2)\) and Mertens’ estimate for \(\sum_{p\le y}1/p\). No assumption on common prime factors of site differences is used.

Take \(M=\lceil 2m/\rho\rceil\). For each arm decompose every prefix through \(M\) into disjoint dyadic intervals with at most one per level. Cauchy–Schwarz and the sum of interval lengths on each level give
\[
 \mathbb E\max_{h\le M}|X([1,h])-\mathbb E X([1,h])|^2
             \ll 4^b\theta_R M(1+\log M)^2
\]
in the arm's own coordinates. Sum this bound over all \(r\) arms, then divide by \(\mathbb P(E)\) to bound its conditional expectation. A constant multiple of the resulting square root bounds all prefix fluctuations simultaneously with conditional probability at least \(3/4\). Including the deterministic mean error gives a bound \(t\le m^{1-\epsilon/2+o(1)}\) and hence \(rt=o(m)\). At length \(M\) each arm has more than \(m\) survivors. For shorter prefixes with total charge at most \(m\), summing \(X_j(L_j)\ge \rho L_j-t\) proves the claim.

Finally, remember \(D\) and the first \(m+1\) survivors of every arm in the chosen profile. These occupy fewer than \(y\) sites altogether. Every unassigned old prime above \(y\) can avoid them all. After this extension the survivor sequence of an arm is unchanged up through its \((m+1)\)-st survivor. The conclusion thus holds for a genuine assignment of all old primes.

Consequently, across a schedule of disjoint new prime budgets, a guarantee using only such marked records and one fresh prime per survivor remains at most \((e^\gamma+o(1))z\) in total. For growing budgets sum the individual \(m\log m\) bounds using \(\sum m\le\pi(z)\). Bounded budgets contribute \(O(\pi(z))\) if the numbers of marked sites and arms for each fixed budget are uniformly bounded. A finite bound here follows by fixing the witness rows, taking one surviving progression of the primes up to a sufficiently large fixed \(y\), and examining \(m+b+1\) successive progression sites on each arm. Each fixed prime above \(y\) can hit at most one of these, and all other large primes can protect the selected sites. The earlier one-sided limit for \(B\) is sharper when no marked metadata are used.

## Many covered tests in a polynomial-sized region

Suppose \(m\le x\le m^C\) and the prescribed points and all arm origins lie in an interval of diameter at most \(m^C\), for fixed \(C\). Preserve the previous bound on \(s\), and assume \(r=o(\log m/\log\log m)\). For each fixed \(c<1\) the same \((e^\gamma+o(1))m\log m\) conclusion now holds with as many as
\[
                       b\le c\min\{\pi(x),m\}
\]
prescribed covered sites. It is enough for \(D\) to omit a residue at each old prime and for \(T\cap D\) to be empty. We construct the covering witnesses.

Choose \(0<a<1-c\). For every \(t\in T\), forbid those reserve primes \(a x<q\le x\) dividing \(\prod_{d\in D}|t-d|\). There are \(O_C(s)\) such primes since each difference is at most a fixed power of \(m\) and \(x\ge m\). The interval provides \((1-a+o(1))\pi(x)\) primes. Greedily assign a distinct admissible \(q_t\) to each \(t\), with forbidden row \(t\bmod q_t\); no prescribed survivor is hit.

Generate the random small rows through \(\min(x,y)\) outside this reserve, where \(y=s+r(m+1)+1\). Initially exclude the reserve from both counts and the variance argument, so the latter uses \(b=0\). Write \(\rho_R\) for the product over these random primes, and \(M=\lceil2m/\rho_R\rceil\). The preceding dyadic argument again gives simultaneous conditional typicality with probability at least \(3/4\). It remains to control the actual free survivors lost when the reserved rows are imposed.

For any candidate \(n\notin D\) in the length-\(M\) arms, put \(\Delta_n=\prod_{d\in D}|n-d|\). Conditional on sparing \(D\), the random rows remain independent. At any \(p\nmid\Delta_n\), the residue of \(n\) is among the choices still available for the forbidden class, so its chance of being hit is at least \(1/p\). Uniformly \(\log\Delta_n=O_C(s\log m)\). Choose \(w=(s+2)\log m(\log\log(3m))^2\). The sum of \(1/p\) over divisors \(p>w\) of \(\Delta_n\) is at most \(\log\Delta_n/(w\log w)=o(1)\). The reserve exclusion raises the inverse product by at most \(\prod_{ax<p\le x}(1-1/p)^{-1}=1+o(1)\). Hence Mertens' theorem bounds
\[
   \mathbb P(n\text{ survives the random rows}\mid D\text{ survives})
             \ll_C \frac{\log\log m}{\log m}.
\]
This is the protected-site Euler-product argument used in Brunel’s manuscript. His application covers selected tests while sparing specified sites. Here we apply it to sites at which fixed reserve rows would otherwise spoil dense prefix counts. [Brunel, protected-site test bounds](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/couverture_par_echelles_687.tex#L10489-L10544)

Each reserve row meets each length-\(M\) arm in at most \(1+M/(ax)\) positions. None is in \(D\). By linearity of expectation, the total number of lost free survivors across all these incidences has conditional mean
\[
             \ll_C r b (1+M/(ax))\frac{\log\log m}{\log m}
             \ll_{a,C} r m\frac{\log\log m}{\log m}=o(m).
\]
Both budget restrictions matter: \(b\le m\) handles the first term, and \(b\le\pi(x)\ll x/\log x\) handles the one containing \(M/x\). Markov's inequality gives loss \(o(m)\) simultaneously with the earlier typicality event. No independence between the two events is needed. Every arm still has more than \(m\) survivors at \(M\), and total prefix lengths with at most \(m\) survivors satisfy \(\rho_R\sum_j L_j\le m+rt+o(m)\). Complete the remaining large rows by protecting the first \(m+1\) survivors per arm as before.

The three arguments received independent mathematical review, including the dyadic conditioning cost and the treatment of reserve-row losses. The randomized extremal construction and asymptotics are recorded on paper. They do not establish an upper bound on \(Y(x)\). A full maximizing old interval encodes many covered sites, and a fresh prime can clear several old survivors in one congruence class; neither feature is controlled by the local singleton guarantee studied here.
