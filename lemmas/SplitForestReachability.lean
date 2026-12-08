import SplitForestBound

namespace Erdos1052.SplitForestDyadic

/-- Reachability uses ordinary supply edges, starting at selected external roots. -/
inductive Reached (vertices roots : List Nat) (ch : Nat → List Nat) : Nat → Prop
  | root {q} : q ∈ roots → Reached vertices roots ch q
  | next {p q} : p ∈ vertices → Reached vertices roots ch p → q ∈ ch p → Reached vertices roots ch q

private theorem uniqueSupplier {ps : List Nat} {ch : Nat → List Nat} {x p q : Nat}
    (nd : (ps.flatMap ch).Nodup) (hp : p ∈ ps) (hq : q ∈ ps)
    (xp : x ∈ ch p) (xq : x ∈ ch q) : p = q := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    change (ch a ++ ps.flatMap ch).Nodup at nd
    have h := List.pairwise_append.mp nd
    rcases List.mem_cons.mp hp with ep | pTail
    · rcases List.mem_cons.mp hq with eq | qTail
      · exact ep.trans eq.symm
      · exact False.elim (h.2.2 x (ep ▸ xp) x (List.mem_flatMap_of_mem qTail xq) rfl)
    · rcases List.mem_cons.mp hq with eq | qTail
      · exact False.elim (h.2.2 x (eq ▸ xq) x (List.mem_flatMap_of_mem pTail xp) rfl)
      · exact ih h.2.1 pTail qTail

private theorem filterChildren {ps : List Nat} {ch : Nat → List Nat} (mark : Nat → Bool)
    (same : ∀ p ∈ ps, ∀ q ∈ ch p, mark q = mark p) :
    (ps.flatMap ch).filter mark = (ps.filter mark).flatMap ch := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (fun r m => same r (by simp [m]))
    have head := same p (by simp)
    rw [List.flatMap_cons, List.filter_append, tail]
    by_cases hp : mark p = true
    · have hc : (ch p).filter mark = ch p :=
        List.filter_eq_self.mpr (fun q m => (head q m).trans hp)
      simp [hp, hc]
    · have hc : (ch p).filter mark = [] :=
        List.filter_eq_nil_iff.mpr (fun q m h => hp ((head q m).symm.trans h))
      simp [hp, hc]

namespace OrdinaryForest

variable {b s : Nat → Nat} (F : OrdinaryForest b s)

private theorem external (nd : F.vertices.Nodup) {q p : Nat} (r : q ∈ F.roots)
    (vp : p ∈ F.vertices) (edge : q ∈ F.children p) : False := by
  have h := List.pairwise_append.mp (F.supplied.nodup nd)
  exact h.2.2 q r q (List.mem_flatMap_of_mem vp edge) rfl

private theorem sameParent (nd : F.vertices.Nodup) {q p t : Nat} (vp : p ∈ F.vertices)
    (vt : t ∈ F.vertices) (qp : q ∈ F.children p) (qt : q ∈ F.children t) : p = t :=
  uniqueSupplier (List.pairwise_append.mp (F.supplied.nodup nd)).2.1 vp vt qp qt

private theorem rootIff (pick : Nat → Bool) (nd : F.vertices.Nodup) {q : Nat}
    (r : q ∈ F.roots) : Reached F.vertices (F.roots.filter pick) F.children q ↔ pick q = true := by
  constructor
  · intro reached
    cases reached with
    | root h => exact (List.mem_filter.mp h).2
    | next vp _ edge => exact False.elim (F.external nd r vp edge)
  · intro h
    exact .root (List.mem_filter.mpr ⟨r,h⟩)

private theorem childIff (pick : Nat → Bool) (nd : F.vertices.Nodup) {p q : Nat}
    (vp : p ∈ F.vertices) (edge : q ∈ F.children p) :
    Reached F.vertices (F.roots.filter pick) F.children q ↔
      Reached F.vertices (F.roots.filter pick) F.children p := by
  constructor
  · intro reached
    cases reached with
    | root h => exact False.elim (F.external nd (List.mem_filter.mp h).1 vp edge)
    | next vt rt et => exact F.sameParent nd vt vp et edge ▸ rt
  · intro rp
    exact .next vp rp edge

/-- Selecting any group of external roots defines a forest with exactly their
descendants and preserves every per-vertex factorization without modification. -/
noncomputable def select (nd : F.vertices.Nodup) (pick : Nat → Bool) : OrdinaryForest b s := by
  classical
  let mark := fun q => decide (Reached F.vertices (F.roots.filter pick) F.children q)
  have rootsEq : F.roots.filter mark = F.roots.filter pick := by
    apply List.filter_congr
    intro q hq
    apply Bool.eq_iff_iff.mpr
    simpa only [mark, decide_eq_true_eq] using F.rootIff pick nd hq
  have same : ∀ p ∈ F.vertices, ∀ q ∈ F.children p, mark q = mark p := by
    intro p vp q edge
    apply Bool.eq_iff_iff.mpr
    simpa only [mark, decide_eq_true_eq] using F.childIff pick nd vp edge
  exact {
    vertices := F.vertices.filter mark
    roots := F.roots.filter pick
    children := F.children
    supplied := by
      simpa only [List.filter_append, rootsEq, filterChildren mark same] using F.supplied.filter mark
    factor := fun p hp => F.factor p (List.mem_filter.mp hp).1
    positive := fun p hp => F.positive p (List.mem_filter.mp hp).1
    evenFactor := fun p hp => F.evenFactor p (List.mem_filter.mp hp).1 }

theorem selectSubset (nd : F.vertices.Nodup) (pick : Nat → Bool) :
    (F.select nd pick).vertices ⊆ F.vertices :=
  fun _ h => (List.mem_filter.mp h).1

theorem selectNodup (nd : F.vertices.Nodup) (pick : Nat → Bool) :
    (F.select nd pick).vertices.Nodup := nd.filter _

theorem selectRoot (nd : F.vertices.Nodup) (pick : Nat → Bool) {q : Nat} (r : q ∈ F.roots) :
    q ∈ (F.select nd pick).vertices ↔ pick q = true := by
  classical
  have v := F.supplied.mem_iff.mpr (List.mem_append_left _ r)
  change q ∈ F.vertices.filter (fun x => decide (Reached F.vertices (F.roots.filter pick) F.children x)) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq, v, true_and]
  exact F.rootIff pick nd r

theorem selectChild (nd : F.vertices.Nodup) (pick : Nat → Bool) {q p : Nat}
    (vp : p ∈ F.vertices) (edge : q ∈ F.children p) :
    q ∈ (F.select nd pick).vertices ↔ p ∈ (F.select nd pick).vertices := by
  classical
  have vq := F.supplied.mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap_of_mem vp edge))
  change q ∈ F.vertices.filter _ ↔ p ∈ F.vertices.filter _
  simp only [List.mem_filter, decide_eq_true_eq, vp, vq, true_and]
  exact F.childIff pick nd vp edge

/-- Root groups with no common member have disjoint full descendant forests. -/
theorem disjointSelections (nd : F.vertices.Nodup) (left right : Nat → Bool)
    (apart : ∀ q ∈ F.roots, left q = true → right q = true → False) {x : Nat}
    (inLeft : x ∈ (F.select nd left).vertices) : x ∉ (F.select nd right).vertices := by
  classical
  have L : Reached F.vertices (F.roots.filter left) F.children x :=
    of_decide_eq_true (List.mem_filter.mp inLeft).2
  intro inRight
  have R : Reached F.vertices (F.roots.filter right) F.children x :=
    of_decide_eq_true (List.mem_filter.mp inRight).2
  clear inLeft inRight
  induction L with
  | root member =>
    obtain ⟨r, l⟩ := List.mem_filter.mp member
    exact apart _ r l ((F.rootIff right nd r).mp R)
  | next vp _ edge ih => exact ih ((F.childIff right nd vp edge).mp R)

end OrdinaryForest
end Erdos1052.SplitForestDyadic
