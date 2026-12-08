# A finite reusable family of genuine color-preserving completions for all original inputs of one density

Let G={0,…,p−1}, I⊆G its prescribed original interval, O=G∖I of cardinal q≥p/2, p≥3. Fix δ with δ|I| integral. There is one family of at most 2q actual exterior subsets, depending only on p,I,δ, for which every single member obeys EVERY ordinary AP error bound below. Suitable nonnegative weights summing to one give exact marginal δ at every exterior point. The same finite weighted family applies to every assignment of exactly δ|I| red interior sites and every true Gowers degree s≥1. No resampling is needed when the interior coloring, cube degree or future AP partition changes. A selected high-cube member may depend on the coloring and degree.

Set t₀=floor(qδ), t₁=ceil(qδ). Choose a cyclic enumeration of O. For each of the at most two distinct sizes t choose a template T_t⊆O, |T_t|=t, such that EVERY cyclic translate T_t+u within the enumeration and EVERY ordinary AP Q in range p satisfy
```
| |(T_t+u)∩Q| − (t/q)|Q∩O| | ≤ sqrt(3 |Q| log p).
```
Such a template exists for each size by choosing one uniform t-set. For each fixed u,Q the intersection on the left is hypergeometric with population q containing t marked sites and draw length |Q∩O|. The two-sided Hoeffding bound for sampling without replacement is ≤2p⁻⁶ (the disjoint case is certain). There are ≤p³ distinct nonempty AP tests by the actual positive step parametrization, and only q≤p cyclic translations. The failure union has probability ≤2p⁻²<1. This argument needs no independence between the rotations and works for t=0,q as well.

Take all cyclic translates of the two templates. Within a fixed t-class use uniform rotations. The marginal chance that a given exterior point is occupied is exactly t/q. Mix the two classes with weights giving expected size qδ; if qδ is integral just use that one class. Thus E1_B=1_A on I and =δ on O for every original red set A, and E|B|=pδ. Every globally empirically centered B agrees with the original balanced target F_A in expectation. The exact genuine-cube Jensen inequality now gives
```
E_family C_s(1_B−|B|/p) ≥ C_s(F_A) .
```
At least one of these at most 2q honest completions achieves C_s(f_B)≥C_s(F_A) with no strict lower-threshold adjustment. Every member independently preserves all colors of A on I; every size satisfies ||B|−pδ|<1 unless already exactly zero.

For each individual member write e=t−qδ with |e|<1, and b=|Q∩O|, h=|Q|. The empirical correction combines exactly with the population drift as e(b/q−h/p). Because 0≤b≤h and q≥p/2 one has −h/p≤b/q−h/p≤h/p. Hence for ALL the original Q and all the chosen members,
```
| ∑_Q(f_B−F_A) | ≤ sqrt(3h log p)+h/p.
```
Summing over any arbitrary AP partition of p points into m cells costs at most sqrt(3mp log p)+1. In particular this simultaneously strengthens the exact R1 H2 AP coefficient and the true R2 aggregate bound. A color-preserving completion with large whole-group cube is available in the family with these AP bounds, without a degree-dependent population or collision penalty.

Finally one may reduce the weighted exterior bank to q+1 members without changing its exact barycenter, by applying finite Carathéodory in the q-dimensional cube of exterior sampling indicators to the vector δ·1_O. All selected members were already good on every AP. For integral qδ the one fixed-size orbit already has q members and constant exact cardinality. These are existence upper bounds; constructing the good templates efficiently for arbitrary p is a separate algorithmic question. The family is intrinsic to this finite problem and does not rely on a presumed multiaffine chart.
