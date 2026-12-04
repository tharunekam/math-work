# A periodicity constraint for bounded unique shortest representations

Paper result, not Lean-checked. It does not resolve MO 489584. No growth or gap hypothesis is used in the main proposition.

Let S be an unbounded set of positive denominations containing 1. Write f(n) for the length of the unique shortest multiset R(n), with f(0)=0. Assume f(n)≤h for all n.

**Proposition.** There is a positive integer p and integers H_0,…,H_{p−1} such that

1. f(n)=H_{n mod p} off a set of upper Banach density zero, and H_r is the eventual limsup of f in that residue class.
2. All sufficiently large denominations are multiples of p. The gcd of the denominations ≥M is exactly p for every sufficiently large M.
3. The finite exceptional set E={s∈S : p does not divide s} maps injectively to the nonzero residues modulo p. More generally every residue has a unique minimum-cardinality representation by the residue classes of E, counted as multisets of the actual denominations. If its length is g(r), then H_r=H_0+g(r).

Here upper Banach density is the limit superior, as interval length tends to infinity, of the supremum of the density over intervals of that length in the nonnegative integers. Finite shifts and finite unions of sets of zero upper Banach density still have zero upper Banach density.

## 1. A translation-invariant pseudometric

For each integer z let D_z={n : f(n+z)≠f(n)}, disregarding finitely many undefined arguments near zero. For each z with positive upper Banach density of D_z, choose a translation-invariant mean μ_z assigning D_z positive measure. One construction averages each bounded sequence on intervals of length tending to infinity with the density of D_z bounded below, and then takes a free ultrafilter limit of these averages. The two end effects from any fixed shift tend to zero. Take one translation-invariant probability mean μ by a convex series of the μ_z with every coefficient positive. In the absence of any such D_z use an arbitrary invariant interval-limit mean. Every individual interval-limit mean vanishes on every upper-Banach-zero set. Thus simultaneously for every z, μ(D_z)=0 if and only if D_z has upper Banach density zero. This last equivalence would not in general hold if μ were chosen as just one arbitrary invariant mean.

Let d(i,j)=μ_n|f(n+i)−f(n+j)| on the integer shifts. This is a translation-invariant pseudometric. If s∈S, the increment f(n+s)−f(n) is at most 1. It is 1 precisely when s belongs to the support of R(n+s). Indeed the two directions follow by appending s and by deleting it from a shortest representation. Translation invariance gives mean zero to the increment. Its mean absolute value is therefore twice the mean of its positive part:

    d(s,0)=2μ_n[ s occurs in R(n) ].

For every finite subset T of S, summing yields ∑_{s∈T} d(s,0)≤2h, since each R(n) contains at most h distinct denominations. Hence d(s,0)→0 as s goes to infinity along S.

Form the complete metric abelian group obtained from Z by quotienting out zero-distance differences and completing the quotient. Inside it, the set consisting of all denomination classes and the identity is compact and countable, since the classes converge to the identity. Its h-fold sumset K is compact and countable. Every nonnegative integer is a sum of at most h denominations, so K is exactly the image of the nonnegative integers; these two sets coincide even before taking closure. This image is a closed compact subsemigroup of a topological group and is a group. Concretely, if the positive multiples of the image of 1 are all different, a convergent subsequence yields arbitrarily large positive differences of indices for which the corresponding multiples tend to the identity. Subtracting 1 in the ambient group puts the inverse of the generator in K by closedness. If the positive multiples are finite, the group assertion is immediate. A countable compact metric group is finite: the Baire category theorem gives an isolated point and translations make each point isolated, after which compactness gives finiteness. Thus K is a finite cyclic group. Let p be its order. The kernel of d on integer shifts is pZ. Since a sequence tending to the identity in a finite metric group eventually equals it, all sufficiently large denominations are divisible by p. Also D_p has upper Banach density zero by the construction of μ.

## 2. Uniform predominance of the maximum in each residue

Let H_r be the eventual limsup of f(n) over n≡r mod p. Choose h+1 distinct denominations divisible by p, and let C be their largest value. For every sufficiently large n≡r with f(n)=H_r, at least one of these denominations, say s, is absent from R(n). Then f(n−s)≥f(n); otherwise appending s supplies a shortest representation containing s. Since n−s is in the same residue class and eventually its rank is at most H_r, this gives f(n−s)=H_r. Taking arbitrarily far n of rank H_r and iterating proves that every sufficiently far interval of length C+1 meets this residue's top-rank set (alternatively use length C+p to avoid endpoint conventions).

For every sufficiently large n≡r with f(n)≠H_r, there is m∈[n,n+C+p] of the same residue and rank H_r. Between n and m there is at least one failed p-translation. Thus this exceptional set is contained, up to a finite set, in the union of finitely many translates of D_p. Its upper Banach density is zero. This proves assertion 1.

## 3. Exceptional coins and the stabilized tail gcd

Every multiset of E with length at most h belongs to a finite list; include the empty multiset. Outside an upper-Banach-zero set, f(n−u)=H_{r−u mod p} for every sum u of one of these finitely many multisets, with r=n mod p. Choose large n of this type in each class and remove from R(n) its entire submultiset V of E. All remaining coins are multiples of p. Consequently the sum u of V represents r modulo p, and optimality of submultisets gives

    H_r=f(n)=f(n−u)+|V|=H_0+|V|.

On the other hand the residues of E generate every residue, since 1∈E if p>1. Let g(r) be the minimum E-multiset size that represents r modulo p (for p=1 use only the empty multiset). It is at most h by the preceding construction. For every minimum multiset U of residue r and every large typical n in r as above, append U to a shortest representation of n−sum(U). It follows that H_r≤H_0+g(r). The two inequalities force H_r=H_0+g(r). In particular in residue 0 every sufficiently typical n has no E in R(n), since g(0)=0.

To prove uniqueness, choose large n in residue r for which the preceding typical assertion in class 0 holds simultaneously at n−sum(U) for every minimum U. Only finitely many excluded shifts with zero upper Banach density need to be avoided. At each such n−sum(U), the unique optimum contains no E. Appending U has exactly H_r coins and hence yields R(n), whose entire E-part must therefore be U. All minimum U coincide. In particular two individual exceptional denominations cannot occupy the same nonzero residue.

Fix M greater than all exceptional coins and write m for the gcd of S∩[M,∞). Then p divides m. Suppose m>p. There are positive-density many n divisible by p and not by m. In every R(n) for those n there must be some coin s<M. In class zero, the upper-Banach-typical R(n) has no E, as just proved. No fixed multiple s of p can belong to R(n) at typical n in that class, since f(n)=f(n−s)=H_0 there, whereas membership requires f(n)=1+f(n−s). Exclude the union of these finitely many zero-density exceptional sets for s<M. This contradicts the positive density just observed. Hence m=p for every sufficiently large M. This proves assertions 2 and 3.

**Remaining obstruction.** For p=1, the theorem says that f(n) equals its eventual maximum on a set of upper Banach density one and, generically, no fixed coin occurs. It does not make this maximum impossible. In particular the proposition gives no proof that p is even or exceeds one. For p=2 it does show that the only odd coin is 1; the existing halving reduction can apply to that particular system.
