# Exact joint periods of cyclic covers with two residues per representative

Let k be positive and let r₁,...,rₖ be positive integers, with M their least common multiple. For a set S of indices let L be the least common multiple of the rᵢ for i in S (empty lcm 1). A remaining index i has normalized period rᵢ/gcd(rᵢ,L). Call the list admissible if, for every proper S, at most two residue classes of each remaining normalized period can be chosen to cover all integers. The choices may depend on S and periods may repeat.

Define H(M) = v₂(M) + Σ_{p odd prime} ((p−1)/2)vₚ(M), and W(M) = H(M) + 1 if M is odd, H(M) if M is even.

**Theorem.** An admissible k-list with joint period M exists if and only if W(M) ≤ k. In particular its greatest possible joint period is 2·3^(k−1).

## A linear independence lemma

Let E₁,...,Eₘ be finite sets of vectors over a field. An independent transversal selects one vector from each Eᵢ and makes all selected vectors linearly independent. Such a transversal exists if and only if the span of the union of the Eᵢ over T has dimension at least |T| for every T. This is the vector form of Rado's theorem. For completeness, necessity follows by taking the selected vectors belonging to T. For sufficiency induct on m. A nonempty proper T attaining equality has an independent transversal by induction, spanning the entire subspace associated to T. Quotient by that subspace. The dimension bounds for the other sets in the quotient follow from the bounds for their unions with T. Their independent transversal in the quotient extends the one for T. In the remaining case every nonempty proper subfamily has at least one dimension of slack. Take any nonzero vector in the last set, project all the other sets modulo its line, and apply induction; the dimension of each union drops by at most one. The empty and singleton families satisfy the claim directly.

## The bound for a single irredundant cover

First suppose a concrete covering collection uses m representatives and is inclusion-minimal at the level of representatives. Deleting any representative destroys coverage. Its joint period is D. A representative consists of one or two residue classes of its own period. Duplicate a single forbidden pattern for the argument. A representative contributing zero classes cannot occur in this minimal collection.

Use the Chinese remainder theorem to identify Z/DZ, as a set, with the product of its prime-power digit coordinates. A residue class modulo r|D fixes a prefix of the p-adic digits for each p. The two residue classes of one representative therefore forbid two assignments on precisely the same coordinates. All coordinate choices in the ambient product are independent.

Let a=v₂(D). Regard the a binary digits as a vector in F₂^a. For every digit j of odd radix p, introduce hⱼ=(p−1)/2 independent formal tokens. Use a direct sum of the dual binary vector space and a vector space with all these tokens as a basis, all over F₂.

For representative i with binary prefix length eᵢ, form an option set Eᵢ of pure vectors, with the following choices.

* Include every nonzero binary linear form supported on its prefix that has the same value on both forbidden binary patterns. These forms together with zero constitute a subspace of dimension at least eᵢ−1. If the binary patterns agree, its dimension is eᵢ.
* Include every token for every odd digit fixed by i.

An independent transversal for a set of representatives gives a way to avoid them simultaneously when the relevant coordinates are free. For each chosen binary form require the opposite of its common forbidden value. Independent forms allow those linear equations to be solved simultaneously over F₂. For each odd digit, at most hⱼ representatives have selected its tokens, since the selected vectors are independent. Each excludes at most two digit values, so in total they exclude at most p−1. Choose any remaining value. Every representative disagrees with each of its forbidden patterns on the chosen digit or the chosen binary test.

The covering collection has no independent transversal, so some subfamily has positive deficiency δ(T)=|T|−rank(E_T), where E_T denotes the union of its option sets. Choose T inclusion-maximal among subfamilies attaining the maximum deficiency. Suppose T is proper. By minimality of the covering collection there is a point z avoiding every representative in T. Lock all of the original digits touched by T at their values in z. In the option vector space let A be the direct sum of the full dual span of the binary prefix touched by T and of all odd tokens belonging to a digit touched by T. Then span(E_T) is contained in A and dim(A) ≤ rank(E_T)+1. All the odd tokens are already in E_T. For the binary part, the supports are nested prefixes, and a representative with longest prefix contributes a space of codimension at most one in its full dual. If no binary digit is touched the extra cost is zero.

For every nonempty S outside T, δ(T∪S) ≤ δ(T)−1, by the maximal choice of T and integrality. Hence rank(E_{T∪S}) ≥ rank(E_T)+|S|+1. The image of E_S in the quotient by A has rank at least rank(E_{T∪S})−dim(A), which is at least |S|. The linear independence lemma gives an independent transversal for the outside representatives modulo A.

For a chosen outside token the associated odd digit was not locked. For a chosen outside binary form, its restriction to the unlocked binary coordinates is independent of the other selected binary forms there. Indeed, a dependence of those restrictions would be a linear combination belonging to A. Their equations thus extend the locked values without changing any original digit touched by T. The free odd digits can be chosen by the same p−1 count as before. This gives a point avoiding both T and its complement, contradicting coverage. This argument locks the actual digits of T; it also applies when the two forbidden patterns differ in both odd and binary coordinates.

Consequently T is the entire family, and m ≥ rank(E_all)+1. All odd-digit tokens occur in the span, since D is the lcm. When a>0 at least one representative fixes all a low binary digits, contributing a space of dimension at least a−1. Therefore m ≥ a+Σⱼhⱼ if a>0. When a=0 the rank is exactly Σⱼhⱼ and m ≥ 1+Σⱼhⱼ. Both conclusions state m ≥ W(D).

## Passing to every preserved subset

Start with any hereditary list and choose an inclusion-minimal subfamily of representatives from a concrete cover on the initial fiber. Let J consist of those representatives and D be their joint period. The preceding result gives |J| ≥ W(D). Preserve J and normalize each remaining period by D. The remainder inherits the hypothesis on all its subsets: successively preserving D and then the normalized lcm E gives exactly the original normalized periods after preserving their union. This identity is proved in `JointPeriodNormalized.lean`. The total joint period is D times the residual joint period. Repeat until the list is exhausted. The blocks partition its k indices and their positive joint periods multiply to M.

The function H is completely additive. Thus k ≥ H(M) plus the number of odd block periods. If M is odd, every block period is odd and at least one block occurs. If M is even the nonnegative block corrections give k ≥ H(M). This proves W(M) ≤ k without presupposing that the original representatives form an irredundant concrete cover.

## Construction and the maximum

Start with a residual class modulo L=1. At a nonterminal prime factor p of M refine that class into p children modulo pL. For odd p use (p−1)/2 representatives of modulus pL, each covering two distinct children, and keep one child for the next stage. For p=2 use one representative to cover one child and keep the other. If M is even, order its factors with 2 last and cover both final binary children with one representative. This uses H(M) representatives. If M is odd, process all odd factors as above, then cover the final residual class with one extra representative. This uses H(M)+1. For M=1 a single modulus-one representative suffices. At every step only the current residual class is refined, so the result partitions all integers. The final modulus is M and all moduli divide M.

For any proper subset of these representatives, choose a point belonging to an omitted representative. Because the cover is a partition, the point avoids every class of the preserved representatives. So does its progression with stride the lcm of their moduli. Restricting each omitted residue class to that progression gives at most one residue class modulo its normalized period, by the linear congruence criterion. This gives the hereditary property. Additional representatives of modulus one can be appended to reach any k ≥ W(M). If any appended representative remains, it can cover the normalized fiber alone; if all appended representatives were preserved, they have no effect on the original periods.

Every odd prime obeys p ≤ 3^((p−1)/2) (for consecutive positive odd integers the ratio is at most 3). For odd M the weighted bound implies M ≤ 3^(k−1). For even M, writing a=v₂(M)≥1 gives M ≤ 2^a·3^(k−a) ≤ 2·3^(k−1). The construction with M=2·3^(k−1) attains the bound. `TernaryCover.lean` separately kernel-checks the explicit ternary partition, its disjointness, and its private points. The complete finite catalogue through six representatives independently agrees with this formula.

This note gives a mathematical proof of the general spectrum. The full vector-space and hereditary block argument has not yet been formalized in Lean.
