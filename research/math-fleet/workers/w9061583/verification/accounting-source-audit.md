# Audit of the finite ordered-representation accounts

The audit uses the Mathlib checkout in the pinned formal-conjectures workspace. The assembly reviewed is `h4/proofs/Erdos28.erdos_28.R1.H1.R3.H1.R1.H4.lean`, SHA-256 `c357df435420db1eb09174f850ac501b4c1118159d4731961931611fc1daf438`. This was a source audit. Independent native Lean receipts for the finite list and histogram identities are in `kernel/collision`.

## Sums and differences

Write $P=T\times T$. At sum $s$, the authoritative definition `sumRep_def` counts the natural antidiagonal filtered by membership of both coordinates in $T$. The product fiber tests the same three conditions in the opposite conjunction order. The pinned `Finset.HasAntidiagonal.mem_antidiagonal` gives the equality of the coordinate sum with $s$. Each ordered pair contributes once.

The pinned additive copy of `mulEnergy_eq_sum_sq'` sums squared pair counts over $T+T$. Every member of this support is at most $2N$ when $T\subseteq[0,N]$. Outside the support the pair fiber is empty. This gives the displayed sum over all of $[0,2N]$.

The quadruples defining `Finset.addEnergy T T` are $((a,b),(c,d))$ with $a+c=b+d$. Partitioning by $h=a-b$ gives the product of the fibers $a-b=h$ and $d-c=h$. Swapping coordinates in the second fiber identifies it with the first fiber and preserves its cardinality. Thus each difference contributes $d_h^2$. Every $h$ lies in $[-N,N]$. At $h=0$ the diagonal map is a bijection from $T$, so $d_0=|T|$. Swapping the pair shows $d_{-h}=d_h$. The interval induction adds the distinct endpoints $-(n+1)$ and $n+1$ and uses the separate base interval ${0}$. Consequently the zero term occurs once and each positive term occurs twice.

## First moments, parity and signed test functions

The sum of all ordered sum multiplicities is $\#P=|T|^2$. For fixed $s$, partition its pair fiber into strict increasing, strict decreasing and diagonal pairs. The first two classes have equal cardinality by coordinate swap. The diagonal class is the image of $\{a\in T:2a=s\}$, which has at most one member. The residue modulo two is therefore exactly the diagonal count. Summing over $s$ counts each $a\in T$ once in bin $2a$. This argument includes $s=0$ and makes no parity assumption on the size of $T$.

For a finite key map $\kappa:P\to H$, the pinned fiberwise sum theorem has the nested bin/fiber sum on its left and the original sum over $P$ on its right. Its symmetric version is the one used by `fiber_weight`. Each restricted summand has the constant value $f(h)$. The sum of this constant is the cardinality of the fiber times $f(h)$ in $\mathbb Z$. Commutativity yields the expression in the code. There is no sign or positivity hypothesis on $f$. Applying this to the signed difference key and the even function $f(|h|)d_h$ gives the absolute-difference kernel with coefficient two on positive differences and coefficient $k$ on $f(0)$.

## Pinned source declarations

| Declaration used | Source inside Mathlib | Signature detail |
| --- | --- | --- |
| `Finset.addEnergy`, `Finset.addEnergy_eq_sum_sq'` | `Combinatorics/Additive/Energy.lean` lines 58 and 127 | Additive declarations generated from multiplicative statements. The definition uses the crossed coordinates; the squared multiplicities use the ordinary pair sum. |
| `Finset.sum_subset`, `Finset.sum_fiberwise_of_maps_to`, `Finset.card_eq_sum_card_fiberwise` | `Algebra/BigOperators/Group/Finset/Basic.lean` lines 195, 256 and 985 | Subset requires zero outside smaller support. Fiberwise sum is bin-first on the left. Cardinal identity is source-first on the left. |
| `Finset.card_equiv`, `Finset.card_image_of_injective`, `Finset.card_le_one`, `Finset.card_union_of_disjoint` | `Data/Finset/Card.lean` lines 415, 254, 699 and 581 | Bijection membership equivalence and image injectivity have the orientations used by the source. |
| `Finset.mem_product`, `Finset.card_product` | `Data/Finset/Prod.lean` lines 61 and 141 | The first coordinate is membership in the left set. The cardinal is the product of the two cardinals. |
| `Finset.mem_filter`, `Finset.filter_eq_empty_iff` | `Data/Finset/Filter.lean` lines 127 and 159 | Filter membership is underlying membership followed by predicate. Empty filter is pointwise negation on members. |
| `Finset.mem_add` | `Algebra/Group/Pointwise/Finset/Basic.lean` line 337 | The generated additive form witnesses $a\in T,b\in T,a+b=s$. |
| `Finset.Icc_eq_empty_of_lt`, `Finset.Icc_self` | `Order/Interval/Finset/Basic.lean` lines 114 and 541 | Both are simp lemmas for the zero base cases. |
| Integer finite intervals | `Data/Int/Interval.lean` line 29 | Supplies the genuine locally finite order on integers. |
| `nsmul_eq_mul` | `Algebra/Ring/Defs.lean` line 188 | The natural scalar becomes the left factor of the multiplication. |

The optional files `accounting-stability-components.patch` and `accounting-stability-assembled.patch` make key and finset parameters explicit, use the upstream H4 file's own pair-injectivity proof on both diagonals, and force the product-fiber rewrite before closing an empty-support bin. The audited mathematical statements and constants are identical in both versions. Full canonical elaboration still requires its own successful receipt.
