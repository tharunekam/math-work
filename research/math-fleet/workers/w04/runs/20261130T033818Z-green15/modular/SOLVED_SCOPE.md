# The gap from 108 to 112 on the 217-point board

**Theorem.** Color the integers 0 through 216 red or blue. Suppose 108 and 112 are red, and 109, 110 and 111 are blue. Suppose this board has neither a red three-term arithmetic progression nor a blue fifteen-term arithmetic progression, each with positive common difference. Then there is an integer `d` between 1 and 108 inclusive such that **both `217−2d` and `217−d` are red**.

The Lean declaration is `OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1`. In its defining namespace, the exact source reads as follows. [Registered statement at the pinned revision](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean)

```lean
def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true
```

## Why the red triple ends at 217

Extend the board by coloring the new point 217 red. The finite certificate proves that every such extension respecting the gap contains a red triple or a blue fifteen-term progression. Its red branches exclude the three possible arithmetic completions of two red points. For example, red 108 and 112 rule out red 104, 110 and 116. Its blue-progression checks require a red point in every fifteen-term progression. Every case split checks both colors. Lean verified all 215 component proofs and the final theorem in one assembled module, then checked the exact H1 declaration in a fresh import. [Full kernel run and final type check](https://github.com/tharunekam/open-math-agents/actions/runs/46362408453/job/141677029431)

A blue progression cannot use the new red point. If it lay entirely below 217, it would violate the original blue-progression hypothesis. Thus the extension has a red triple. A red triple entirely below 217 would violate the original red-triple hypothesis, so the triple must contain 217. Its positive common difference makes 217 the last term. Writing the triple as `a, a+d, a+2d` gives `a=217−2d` and `a+d=217−d`. Since `a≥0`, `2d≤217` and hence `d≤108`. These are precisely the two original red points and the witness required by `Fin 109`.

## Where this theorem sits

The immediate parent ranges over the position `p` of the first red point after 108 for `112≤p≤114`. Its registered reduction requires three implications. H1 treats `p=112`, H2 treats `p=113`, and H3 treats `p=114`. The 19 further reductions and 56 terminal proofs subdivide only H1. They give a second kernel-checked proof of the same gap-112 statement. [Three-way parent reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean) · [19 reduction checks](https://github.com/tharunekam/open-math-agents/actions/runs/46369863443) · [56 terminal proof checks](https://github.com/tharunekam/open-math-agents/actions/runs/46372047914/job/141709914769)

The original catalog entry `Green14.W_3_15` states `W 3 15 = 218` and is classified as a known result. Its formalization has further branches, including those required to handle other gap positions. The kernel evidence above establishes the specified H1 implication. The final registration audit will match every official pull-request verdict and all 75 files to one immutable revision of fork `main`. [Original reduction for the catalog equality](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/Green14.W_3_15.R1.lean)
