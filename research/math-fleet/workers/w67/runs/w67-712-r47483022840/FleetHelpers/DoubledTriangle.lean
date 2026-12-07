import FleetHelpers.PairStarRestoration

namespace FleetHelpers.DoubledTriangle

open Finset FleetHelpers.PairStarRestoration

variable {V : Type*} [DecidableEq V]

theorem opposedSpokes (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (r s x y : V) (rs : r ≠ s) (xr : x ≠ r) (xs : x ≠ s)
    (yr : y ≠ r) (ys : y ≠ s) (xy : x ≠ y)
    (rxy : triple r x y ∈ F) (sxy : triple s x y ∈ F)
    (rsx : triple r s x ∈ F) (rsy : triple r s y ∈ F) : False := by
  classical
  let W : Finset V := {x,y}
  have members (z : V) (hz : z ∈ W) : z = x ∨ z = y := by
    simpa [W] using hz
  have away (z : V) (hz : z ∈ W) : z ≠ r ∧ z ≠ s := by
    rcases members z hz with h | h
    · exact h.symm ▸ ⟨xr,xs⟩
    · exact h.symm ▸ ⟨yr,ys⟩
  have eq : restore F r s W = F := by
    apply union_eq_left.mpr
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    rcases members z hz with h | h
    · exact h.symm ▸ rsx
    · exact h.symm ▸ rsy
  have ind := independentOfSafe F r s W rs away (eq.symm ▸ safe)
  rcases ind x (by simp [W]) y (by simp [W]) xy with h | h
  · exact h rxy
  · exact h sxy

theorem blankSpoke (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (root : Bool → V) (s : V) (leaf : Fin 3 → V) (inj : Function.Injective leaf)
    (away : ∀ b, root b ≠ s) (lr : ∀ i b, leaf i ≠ root b) (ls : ∀ i, leaf i ≠ s)
    (both : ∀ b i j, i ≠ j → triple (root b) (leaf i) (leaf j) ∈ F)
    (old : ∀ i j, i ≠ j → triple s (leaf i) (leaf j) ∈ F) :
    ∃ i, ∀ b, triple (root b) s (leaf i) ∉ F := by
  classical
  by_contra! occupied
  obtain ⟨a,ha⟩ := occupied (0 : Fin 3)
  obtain ⟨b,hb⟩ := occupied (1 : Fin 3)
  obtain ⟨c,hc⟩ := occupied (2 : Fin 3)
  have diff (i j : Fin 3) (ij : i ≠ j) (x y : Bool)
      (hx : triple (root x) s (leaf i) ∈ F) (hy : triple (root y) s (leaf j) ∈ F) : x ≠ y := by
    intro same
    subst y
    exact opposedSpokes F safe (root x) s (leaf i) (leaf j) (away x)
      (lr i x) (ls i) (lr j x) (ls j) (fun eq => ij (inj eq))
      (both x i j ij) (old i j ij) hx hy
  have ab := diff 0 1 (by decide) a b ha hb
  have ac := diff 0 2 (by decide) a c ha hc
  have bc := diff 1 2 (by decide) b c hb hc
  cases a <;> cases b <;> cases c <;> simp_all

#print axioms opposedSpokes
#print axioms blankSpoke

end FleetHelpers.DoubledTriangle
