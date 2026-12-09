import Reduction.Core01

/-! Edge bounds for an arbitrary straight-line plane graph and its triangle-free
subgraphs. The face-incidence count and the forest-path construction adapt
Naveen Stewart's Apache-2.0 Core01 development, pinned at
d2bab08b0fbd5537310ec2e859107bbc042dd64d. -/

open Set EstablishedExternalResults
open scoped Classical BigOperators
namespace W57.PlaneGirth

theorem nonforest_three_or_triangle {B : Finset (Sym2 ℂ)}
    (hnd : ∀ e ∈ B, ¬e.IsDiag) (hnf : ¬IsForestE B) :
    3 ≤ B.card ∧ (B.card=3 → ∃ a b c, s(a,b) ∈ B ∧ s(b,c) ∈ B ∧ s(a,c) ∈ B) := by
  classical
  unfold IsForestE at hnf
  push_neg at hnf
  obtain ⟨a,b,hab,hr⟩ := hnf
  let R := B.erase s(a,b)
  let G : SimpleGraph ℂ := SimpleGraph.fromEdgeSet (R : Set (Sym2 ℂ))
  have hadj (x y : ℂ) : G.Adj x y ↔ s(x,y) ∈ R ∧ x ≠ y := by
    simp [G,SimpleGraph.fromEdgeSet_adj]
  have lift (x y : ℂ) (he : s(x,y) ∈ R) : G.Adj x y :=
    (hadj x y).2 ⟨he,fun hn => hnd _ (Finset.mem_of_mem_erase he) (Sym2.mk_isDiag_iff.mpr hn)⟩
  have lift_walk (y : ℂ) (walk : Relation.ReflTransGen (fun x y => s(x,y) ∈ R) a y) : G.Reachable a y := by
    induction walk with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ h ih => exact ih.trans (SimpleGraph.Adj.reachable (lift _ _ h))
  obtain ⟨⟨w,hw⟩⟩ : Nonempty (G.Path a b) := ⟨(lift_walk b hr).some.toPath⟩
  have hwE : ∀ e ∈ w.edges, e ∈ R := by
    intro e he
    have hm := w.edges_subset_edgeSet he
    induction e using Sym2.ind with | _ x y => exact ((hadj _ _).1 hm).1
  have hlen : w.length ≤ R.card := by
    rw [← SimpleGraph.Walk.length_edges,← List.toFinset_card_of_nodup hw.isTrail.edges_nodup]
    exact Finset.card_le_card fun e he => hwE e (List.mem_toFinset.mp he)
  have hBc : B.card=R.card+1 := (Finset.card_erase_add_one hab).symm
  cases w with
  | nil => exact (hnd _ hab (Sym2.mk_isDiag_iff.mpr rfl)).elim
  | cons h₁ w₁ =>
    rename_i c
    cases w₁ with
    | nil => exact (Finset.notMem_erase _ _ ((hadj _ _).mp h₁).1).elim
    | cons h₂ w₂ =>
      cases w₂ with
      | nil =>
        simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil] at hlen
        exact ⟨by omega, fun _ => ⟨a,c,b,Finset.mem_of_mem_erase ((hadj _ _).mp h₁).1,
          Finset.mem_of_mem_erase ((hadj _ _).mp h₂).1,hab⟩⟩
      | cons h₃ w₃ =>
        simp only [SimpleGraph.Walk.length_cons] at hlen
        exact ⟨by omega,by omega⟩

/-- The two standard planar edge estimates follow from the lower bound on the
number of distinct boundary edges of each face other than one fixed face. -/
theorem face_bound {X : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph X E)
    (hne : X.Nonempty) {g : ℕ} (hg : ∀ B ⊆ E, ¬IsForestE B → g ≤ B.card) :
    g*(E.card+1) ≤ g*X.card+2*E.card := by
  classical
  obtain ⟨p, hp⟩ := exists_not_mem_drawing X E
  have hfin := faces_finite hP
  set F := hfin.toFinset with hFdef
  set f0 := connectedComponentIn (drawing X E)ᶜ p with hf0def
  have hf0 : f0 ∈ F := hfin.mem_toFinset.2 (mem_faces_iff.2 ⟨p, hp, rfl⟩)
  set F' := F.erase f0 with hF'def
  have hfaces : ∀ f ∈ F', f ∈ faces X E := fun f hf =>
    hfin.mem_toFinset.1 (Finset.mem_of_mem_erase hf)
  have hpf : ∀ f ∈ F', p ∉ f := by
    intro f hf hpf
    obtain ⟨x, hx, rfl⟩ := mem_faces_iff.1 (hfaces f hf)
    exact (Finset.mem_erase.1 hf).1 (connectedComponentIn_eq hpf)
  have heul := euler_ineq _ rfl hP hne
  rw [hfin.encard_eq_coe_toFinset_card] at heul
  have heul' : E.card + 2 ≤ F.card + X.card := by exact_mod_cast heul
  have hF'c : F'.card + 1 = F.card := Finset.card_erase_add_one hf0

  have hsum : ∑ f ∈ F', (bdryEdges E f).card ≤ 2 * E.card := by
    calc ∑ f ∈ F', (bdryEdges E f).card
        = ∑ f ∈ F', ∑ e ∈ E, if e ∈ bdryEdges E f then 1 else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext e
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨Finset.mem_of_mem_filter _ h, h⟩, fun h => h.2⟩
      _ = ∑ e ∈ E, (F'.filter (fun f => e ∈ bdryEdges E f)).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ e ∈ E, 2 := by
          refine Finset.sum_le_sum fun e he => ?_
          have h2 := encard_faces_bdry_le_two hP he
          have hsub : ((F'.filter (fun f => e ∈ bdryEdges E f) : Finset (Set ℂ)) : Set (Set ℂ)) ⊆
              {f ∈ faces X E | e ∈ bdryEdges E f} := by
            intro f hf
            rw [Finset.coe_filter] at hf
            exact ⟨hfaces f hf.1, hf.2⟩
          have := (encard_le_encard hsub).trans h2
          rw [Set.encard_coe_eq_coe_finsetCard] at this
          exact_mod_cast this
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

  have bounds (f : Set ℂ) (hf : f ∈ F') : g ≤ (bdryEdges E f).card :=
    hg _ (Finset.filter_subset _ _) (not_forest_bdryEdges hP (hfaces f hf) hp (hpf f hf))
  have low : g*F'.card ≤ ∑ f ∈ F', (bdryEdges E f).card := by
    rw [mul_comm,← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum bounds
  have euler : E.card+1 ≤ X.card+F'.card := by omega
  calc
    g*(E.card+1) ≤ g*(X.card+F'.card) := Nat.mul_le_mul_left g euler
    _ ≤ g*X.card+2*E.card := by rw [Nat.mul_add]; omega

theorem plane_edge_bounds {X : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : IsPlaneGraph X E)
    (hne : X.Nonempty) :
    E.card ≤ 3*X.card ∧
    ((∀ a b c, s(a,b) ∈ E → s(b,c) ∈ E → s(a,c) ∉ E) → E.card ≤ 2*X.card) := by
  have get {B : Finset (Sym2 ℂ)} (hBE : B ⊆ E) (h : ¬IsForestE B) :=
    nonforest_three_or_triangle (fun e he => hP.not_diag e (hBE he)) h
  constructor
  · have hb := face_bound hP hne (g:=3) (fun _ hBE h => (get hBE h).1)
    omega
  · intro htri
    have hb := face_bound hP hne (g:=4) (by
      intro B hBE h
      obtain ⟨h₃,ht⟩ := get hBE h
      by_contra! hn
      obtain ⟨a,b,c,hab,hbc,hac⟩ := ht (by omega)
      exact htri a b c (hBE hab) (hBE hbc) (hBE hac))
    omega

#print axioms nonforest_three_or_triangle
#print axioms plane_edge_bounds
end W57.PlaneGirth
