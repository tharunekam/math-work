# Dyadic augmentation of shortest multisets

Lean 4.33.1 checked the single-digit theorem `IndependentCoins489584.augment_digit` and the finite-mask theorem `IndependentCoins489584.protect_mask` in `ProtectedCoinMasks.lean`. Both take the explicit premise `NoLowDyadicRay R H`. This says that for every starting total $x$, exponent $e$ and rank $q<H$, some point $x+2^e+t2^e$ has rank greater than $q$. The single-digit theorem uses the archived rank-ray proof. The mask theorem assumes the original total is at least $2^k$, has positive rank $q$, and omits all the proposed digits. It applies to a strictly decreasing list of exponents $e$ satisfying $e+q\le k$ and $q+\lvert I\rvert\le H$ when the entire binary prefix through $2^k$ is available. It identifies the unique shortest multiset after all insertions.

`kernel-receipt.json` records the exact command, inputs, source and output hashes. `kernel.log` reports `propext`, `Classical.choice`, and `Quot.sound` for each theorem. The derivation from the periodic rank profile below, the contiguous window for arbitrary periods, and the residue counts are paper arguments. The registered MO 489584 conjecture remains open in this work.

Let the first nonbinary denomination follow the complete binary prefix through $B=2^k$. Write $R(n)$ for the unique shortest multiset and $f(n)$ for its cardinality. Prior work gives $f(n)\le k$. Write $H$ for the eventual limsup of $f$. The periodicity theorem gives a positive period $p$, with $f(n)=H_{n\bmod p}$ outside an upper-Banach-density-zero set. Some residue has height $H$.

## A progression test

Suppose $f(x)=q\ge1$, $Q>0$, $Q\notin R(x)$, $x\ge2^qQ$, and $2^iQ\in S$ for every $0\le i\le q$. If some residue $j\equiv x\pmod{\gcd(p,Q)}$ has $H_j>q$, then

$$
R(x+Q)=R(x)\uplus\{Q\}.
$$

Appending $Q$ gives the upper bound $q+1$. If the bound is attained, uniqueness gives the asserted multiset. Otherwise the archived theorem `rank_step_ray` makes the entire progression $x+Q+tQ$ have rank at most $q$. The progression meets $j\bmod p$ in an infinite arithmetic progression by the congruence condition. That subprogression has positive upper Banach density. The exceptional set in the periodicity theorem has zero upper Banach density, which contradicts $H_j>q$.

## Protected masks for odd periods

Assume $p$ is odd, including $p=1$. Let $U=R(x)$ have length $1\le r\le H$, with every coin of $U$ greater than $B$. For every subset $I\subseteq\{0,\ldots,k-r\}$ of at most $H-r$ exponents,

$$
R\!\left(x+\sum_{e\in I}2^e\right)= U\uplus\{2^e:e\in I\}.
$$

Insert the powers in decreasing order. Before the $j$-th insertion the rank is $q=r+j-1<H$. The $j$-th exponent satisfies $e\le k-r-(j-1)=k-q$. The full chain from $Q=2^e$ through $2^q Q\le B$ is therefore present. The current total exceeds $B$ and the new digit is absent from its multiset. Since $Q$ is a power of two and $p$ is odd, its progression visits every residue. Apply the preceding test at each step. Distinct all-high cores and their distinct masks give disjoint totals, since the optimum uniquely recovers its high multiset and its small powers.

For arbitrary $p$, the weaker consecutive window $R(x+t)=U\uplus\operatorname{binary}(t)$ for $0\le t<2^{H-r}$ follows by stepping by one and using `rank_step_ray_of_large_count_change`. Whenever $f(x+t)<H$, an incremental rank increase gives the optimum by appending 1. If the rank does not increase, a change in the count of any member of $U$ would give an eventual upper bound $f(x+t)$ on the entire remaining tail. Thus all members of $U$ persist. The remaining sum $t+1<B$ has its ordinary binary optimum by substitution into the full optimum. For all steps in this window except the last endpoint the induction hypothesis gives $r+\operatorname{wt}(t)<H$. The same argument backwards shows $f(x-1)=H$ if $x$ lies beyond the eventual upper-bound threshold and $x-1\ge B$: an increase at $x$ would put 1 in $U$, and preservation of all members of $U$ at $x-1$ would give a sum at least $x$.

## Counting residues for odd $p>1$

Put $h_0=H_0$ and $m=H-h_0$. The archived periodicity theorem identifies $H_j-h_0$ with the minimum number of exceptional denominations needed to realize $j\bmod p$, uniquely as a multiset $E(j)$ of actual denominations. Here exceptional means not divisible by $p$. Beyond a zero-upper-Banach-density set, the exceptional part of $R(n)$ equals $E(n\bmod p)$. For any fixed threshold, choose a sufficiently large multiple $n$ whose optimum has height $h_0$, contains no coin below that threshold and whose finitely many mask translates all have their typical exceptional parts. This simultaneous choice follows from the archived periodicity argument: on the zero class the typical optimum has no exceptional coins, and membership of each fixed multiple-of-$p$ coin forces a rank difference with its translate. Take the threshold above $B$ and all the exceptional denominations.

Every binary power is exceptional because $p>1$ is odd. Therefore for each mask $I\subseteq\{0,\ldots,k-h_0\}$ of size at most $m$, the unique exceptional residue multiset of its sum is precisely the set of powers indexed by $I$. Two masks with the same residue must coincide. This proves

$$
p\ \ge\ \sum_{j=0}^m {k-h_0+1\choose j}\ \ge\ 2^{m+1}-1.
$$

The final inequality uses $k\ge H=h_0+m$ and the masks on exponents $0,\ldots,m$ other than the full mask. This strengthens the $2^m$ bound recorded in `fresh/RESIDUE_CONSTRAINTS.md` for odd $p>1$. The exception-injectivity condition $\operatorname{ord}_p(2)>k$ also applies.

## Nontrivial odd part of an even period

Write $p=2^v d$ with $d>1$ odd. Restrict to binary exponents at least $v$, so every augmented total stays in the subgroup of multiples of $2^v$ modulo $p$. Within that subgroup each dyadic step visits every residue. Put $m_v=\max_{2^v\mid j}(H_j-h_0)$. When $v\le k-h_0$, the same choice of a generic multiple of $p$ and the same proof give

$$
d\ge \sum_{j=0}^{m_v} {k-h_0-v+1\choose j}.
$$

Here binomial coefficients above the number of available digits are zero. Each chosen power is exceptional because the odd divisor $d>1$ divides no power of two. The final count is over the $d$ residues of the subgroup. The estimate supplies no bound on $d$ from above.

## Prior scope and remaining cases

`uniform/RECORD_WINDOWS.md` already proves the contiguous window for a single large denomination. `fresh/RESIDUE_CONSTRAINTS.md` compares a contiguous window at a typical multiple to the periodic residue profile. `uniform/PLATEAU_LOCAL_MODEL.md` realizes arbitrary fixed windows and masks for proper submultisets of prescribed finite plateaus. The progression argument above applies to every all-high optimum, and the odd-period conclusion uses the global periodicity and kernel-checked ray implication.

None of these statements forces $p>1$. In the $p=1$ case all cores of rank less than $H$ belong to a zero-upper-Banach-density set, while a core of length exactly $H$ admits only the empty mask in this argument. At odd $p>1$ the counting bound still permits large periods. An additional constraint relating different large cores, or an upper bound on $p$, would be needed to resolve those possibilities.
