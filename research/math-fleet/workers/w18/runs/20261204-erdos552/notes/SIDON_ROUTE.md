# Sidon sum-graph route for w18 / Erdős 552(ii)

## Source status

`lean-work/W18Sidon.lean` is a zero-placeholder proof candidate. It has not yet
been checked by Lean. It imports the verified local W18Counting dependency via
W18Bridge, which is itself awaiting its first successful full compilation.
No upstream solution or theorem completion is claimed.

## Construction

Use Formal Conjectures `IsSidon`, whose quantifiers include repeated summands:
if a+b=c+d for a,b,c,d in A, then the unordered pairs coincide.
For a finite abelian group Γ define adjacency by x != y and x+y in A.
If distinct a,b have common neighbors x,y, the Sidon equation
(a+x)+(b+y)=(a+y)+(b+x) forces x=y or a=b. Hence no C4 embeds.
For each vertex x, the neighbor set is (A-x) with x removed, so its degree is
|A|-1 when 2x is in A, and |A| otherwise. No condition excluding 2-torsion is
needed for this implication; the strong Sidon property is essential.

## Explicit unproved sufficient hypothesis

Fix natural constants c and N0. Suppose there is a family of finite abelian
groups Γ_N and strong Sidon sets A_N for every N >= N0 such that

  card Γ_N = N,
  Nat.sqrt N <= card A_N + c.

The source proves the conditional conclusion, not the existence of this family.
For n >= N0 with c+1 <= Nat.sqrt n, set d=Nat.sqrt n-c-1 and N=n+d.
Monotonicity of Nat.sqrt gives card A_N-1 >= d. Thus Γ_N's sum graph on N vertices
is C4-free with minimum degree at least N-n. The exact W18Bridge witness lemma
therefore gives graphRamsey(C4,K1,n) > N.
Since real sqrt(n) < Nat.sqrt n+1,

  graphRamsey(C4,K1,n) > n+real sqrt(n)-(c+2).

Consequently the deficit set for the positive real constant c+2 is contained
in {0,...,max(N0,(c+1)^2)-1}; it is finite. This condition would disprove the
exact statement of Erdős 552(ii). No known construction has been asserted to
satisfy the all-sufficiently-large-orders hypothesis.

## Dependency change

W18Bridge gained `lt_c4_star_ramsey_of_finite_witness`, transporting any finite
vertex type to `Fin (Fintype.card V)` via `G.overFin rfl` and `G.overFinIso rfl`.
All earlier statements remain unchanged.

## Related formalization and scope

David B. Hulak, Arthur F. Ramos, and Ruy J. G. B. de Queiroz,
[Formalizing Singer Sidon Constructions and Sidon Set Infrastructure in Lean 4](https://arxiv.org/abs/2605.03274v2),
arXiv:2605.03274v2, revised 12 May 2026, report a formalized Sidon set
of size q+1 in the cyclic group of order q²+q+1 for every prime power q.
Their abstract also distinguishes a conditional asymptotic reduction from
unconditional results. The sparse Singer orders do not supply the uniform
all-orders hypothesis above. This packet claims no novelty for the sum-graph
construction and has not imported or ported that paper's implementation.
The abstract was independently opened on 4 December 2026.
