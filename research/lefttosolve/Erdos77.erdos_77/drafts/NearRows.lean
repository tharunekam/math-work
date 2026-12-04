import AnchorCore

namespace Erdos77NearRows

open Erdos77PatternCapacity Erdos77AnchorCore

/-- A family of pairwise disjoint finite witnesses cannot all meet
a set with fewer elements than the number of witnesses. -/
theorem exists_disjoint_of_card_lt {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (D : Finset V)
    (hpair : ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T)
    (hcard : D.card < F.card) : ∃ S ∈ F, Disjoint S D := by
  classical
  by_contra! hn
  have hw : ∀ S : {S // S ∈ F}, ∃ v, v ∈ S.val ∧ v ∈ D := by
    intro S
    by_contra! h
    apply hn S.val S.property
    apply Finset.disjoint_left.mpr
    intro v hv hd
    exact h v hv hd
  let f : {S // S ∈ F} → {v // v ∈ D} :=
    fun S => ⟨Classical.choose (hw S), (Classical.choose_spec (hw S)).2⟩
  have hf (S : {S // S ∈ F}) : (f S).val ∈ S.val :=
    (Classical.choose_spec (hw S)).1
  have hi : Function.Injective f := by
    intro S T heq
    apply Subtype.ext
    by_contra hne
    have hd := hpair S.val S.property T.val T.property hne
    have he : (f S).val = (f T).val := congrArg Subtype.val heq
    exact Finset.disjoint_left.mp hd (hf S) (by rw [he]; exact hf T)
  have hle := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_coe] at hle
  omega

theorem pair_isClique_of_adj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    G.IsClique (({x,y} : Finset V) : Set V) := by
  intro a ha b hb hab
  change a ∈ ({x,y} : Finset V) at ha
  change b ∈ ({x,y} : Finset V) at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact False.elim (hab rfl)
  · exact hxy
  · exact hxy.symm
  · exact False.elim (hab rfl)

/-- If both colors have a common (K-1)-clique witness, neither color
is permitted on the edge between the two distinct new vertices. -/
theorem pair_forbidden_by_two_cores {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R B : Finset V) (x y : V) (K : ℕ)
    (hr : CapOn G (fun _ => True) K)
    (hb : CapOn Gᶜ (fun _ => True) K)
    (hR : G.IsClique (R : Set V)) (hB : Gᶜ.IsClique (B : Set V))
    (hRs : R.card+1=K) (hBs : B.card+1=K)
    (hdR : Disjoint R ({x,y} : Finset V))
    (hdB : Disjoint B ({x,y} : Finset V))
    (hcR : ∀ s ∈ R, ∀ t ∈ ({x,y} : Finset V), G.Adj s t)
    (hcB : ∀ s ∈ B, ∀ t ∈ ({x,y} : Finset V), Gᶜ.Adj s t) :
    x=y := by
  by_contra hxy
  have hcard : ({x,y} : Finset V).card = 2 := by simp [hxy]
  by_cases he : G.Adj x y
  · have hh := anchored_fiber_clique_cap G R ({x,y} : Finset V) K
      hr hR hdR hcR _ (fun _ hv => hv) (pair_isClique_of_adj G he)
    omega
  · have he' : Gᶜ.Adj x y := by simp [SimpleGraph.compl_adj, hxy, he]
    have hh := anchored_fiber_clique_cap Gᶜ B ({x,y} : Finset V) K
      hb hB hdB hcB _ (fun _ hv => hv) (pair_isClique_of_adj Gᶜ he')
    omega

/-- Robust common-core gate. D contains all disagreements of two proposed
rows. A disjoint witness family larger than D in each color rules out
the two rows together, even when the chosen common cores vary by pair. -/
theorem robust_pair_exclusion {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (FR FB : Finset (Finset V)) (D : Finset V)
    (x y : V) (K : ℕ)
    (hr : CapOn G (fun _ => True) K)
    (hb : CapOn Gᶜ (fun _ => True) K)
    (hpairR : ∀ S ∈ FR, ∀ T ∈ FR, S ≠ T → Disjoint S T)
    (hpairB : ∀ S ∈ FB, ∀ T ∈ FB, S ≠ T → Disjoint S T)
    (hcardR : D.card < FR.card) (hcardB : D.card < FB.card)
    (hRdata : ∀ S ∈ FR, G.IsClique (S : Set V) ∧ S.card+1=K ∧
      Disjoint S ({x,y} : Finset V) ∧
      ∀ s ∈ S, s ∉ D → ∀ t ∈ ({x,y} : Finset V), G.Adj s t)
    (hBdata : ∀ S ∈ FB, Gᶜ.IsClique (S : Set V) ∧ S.card+1=K ∧
      Disjoint S ({x,y} : Finset V) ∧
      ∀ s ∈ S, s ∉ D → ∀ t ∈ ({x,y} : Finset V), Gᶜ.Adj s t) :
    x=y := by
  obtain ⟨R,hRF,hRD⟩ := exists_disjoint_of_card_lt FR D hpairR hcardR
  obtain ⟨B,hBF,hBD⟩ := exists_disjoint_of_card_lt FB D hpairB hcardB
  obtain ⟨hR,hRs,hdR,hcR⟩ := hRdata R hRF
  obtain ⟨hB,hBs,hdB,hcB⟩ := hBdata B hBF
  exact pair_forbidden_by_two_cores G R B x y K hr hb hR hB hRs hBs hdR hdB
    (fun s hs t ht => hcR s hs (Finset.disjoint_left.mp hRD hs) t ht)
    (fun s hs t ht => hcB s hs (Finset.disjoint_left.mp hBD hs) t ht)

#print axioms exists_disjoint_of_card_lt
#print axioms pair_isClique_of_adj
#print axioms pair_forbidden_by_two_cores
#print axioms robust_pair_exclusion

end Erdos77NearRows
