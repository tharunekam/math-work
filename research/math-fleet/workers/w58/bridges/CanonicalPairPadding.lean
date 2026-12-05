import PairPaddingCycleBridge

/-! Identify the four-rail matching construction with the usual cube on
Fin (n+2). The first two bits select the rail. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2

namespace MathFleet.W58.CanonicalPairPadding

open MathFleet.W58.PairPadding (Rail partner)

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev flip {n : ℕ} (v : Cube n) (i : Fin n) := Function.update v i (!v i)

def view {n : ℕ} (v : Cube (n+2)) : Cube n × Rail :=
  (fun i => v i.succ.succ, v 0, v (0 : Fin (n+1)).succ)

def assemble {n : ℕ} (w : Cube n × Rail) : Cube (n+2) :=
  Fin.cons w.2.1 (Fin.cons w.2.2 w.1)

@[simp] theorem view_assemble {n : ℕ} (w : Cube n × Rail) : view (assemble w) = w := by
  obtain ⟨x,a,b⟩ := w
  simp [view, assemble]

@[simp] theorem assemble_view {n : ℕ} (v : Cube (n+2)) : assemble (view v) = v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [assemble, view]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp [assemble, view]
    · simp [assemble, view]

def rails (n : ℕ) : Cube (n+2) ≃ Cube n × Rail :=
  ⟨view, assemble, assemble_view, view_assemble⟩

theorem view_flip_old {n : ℕ} (v : Cube (n+2)) (i : Fin n) :
    view (flip v i.succ.succ) = (flip (view v).1 i, (view v).2) := by
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · subst j
      simp [view, flip]
    · have h' : j.succ.succ ≠ i.succ.succ := fun e => h (Fin.succ_inj.mp (Fin.succ_inj.mp e))
      simp [view, flip, h, h']
  · apply Prod.ext
    · change Function.update v i.succ.succ (!v i.succ.succ) 0 = v 0
      apply Function.update_of_ne
      intro h
      have hval := congrArg Fin.val h
      change 0 = i.val + 1 + 1 at hval
      omega
    · change Function.update v i.succ.succ (!v i.succ.succ)
          (0 : Fin (n+1)).succ = v (0 : Fin (n+1)).succ
      apply Function.update_of_ne
      intro h
      have hval := congrArg Fin.val h
      change 1 = i.val + 1 + 1 at hval
      omega

theorem view_flip_first {n : ℕ} (v : Cube (n+2)) :
    view (flip v 0) = ((view v).1, partner false (view v).2) := by
  apply Prod.ext
  · funext j
    simp [view, flip]
  · simp [view, flip, partner]

theorem view_flip_second {n : ℕ} (v : Cube (n+2)) :
    view (flip v (0 : Fin (n+1)).succ) = ((view v).1, partner true (view v).2) := by
  apply Prod.ext
  · funext j
    change Function.update v (0 : Fin (n+1)).succ
        (!v (0 : Fin (n+1)).succ) j.succ.succ = v j.succ.succ
    apply Function.update_of_ne
    intro h
    have hval := congrArg Fin.val h
    change j.val + 1 + 1 = 1 at hval
    omega
  · simp [view, flip, partner]

def graph {n : ℕ} (H : Rail → SimpleGraph (Cube n)) (color : Cube n → Bool) :
    SimpleGraph (Cube (n+2)) := (PairPadding.graph H color).comap (rails n)

theorem graph_le {n : ℕ} (H : Rail → SimpleGraph (Cube n)) (color : Cube n → Bool)
    (hH : ∀ y, H y ≤ hypercube n) : graph H color ≤ hypercube (n+2) := by
  intro v w e
  change PairPadding.Horizontal H (view v) (view w) ∨
    PairPadding.Vertical color (view v) (view w) at e
  apply hypercube_adj_iff_exists_flip.mpr
  rcases e with h | h
  · obtain ⟨i,hi⟩ := hypercube_adj_iff_exists_flip.mp (hH _ h.2)
    refine ⟨i.succ.succ, (rails n).injective ?_⟩
    change view w = view (flip v i.succ.succ)
    rw [view_flip_old]
    exact Prod.ext hi h.1.symm
  · cases hc : color (view v).1 with
    | false =>
      refine ⟨0, (rails n).injective ?_⟩
      change view w = view (flip v 0)
      rw [view_flip_first]
      exact Prod.ext h.1.symm (by simpa only [hc] using h.2)
    | true =>
      refine ⟨(0 : Fin (n+1)).succ, (rails n).injective ?_⟩
      change view w = view (flip v (0 : Fin (n+1)).succ)
      rw [view_flip_second]
      exact Prod.ext h.1.symm (by simpa only [hc] using h.2)

private theorem degree_comap_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (H : SimpleGraph β) (v : α) : (H.comap e).degree v = H.degree (e v) := by
  classical
  have hsets : ((H.comap e).neighborFinset v).map e.toEmbedding = H.neighborFinset (e v) := by
    ext w
    rw [mem_map, mem_neighborFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_neighborFinset (H.comap e) v u).mp hu
    · intro h
      refine ⟨e.symm w, (mem_neighborFinset (H.comap e) v (e.symm w)).mpr ?_,
        e.apply_symm_apply w⟩
      change H.Adj (e v) (e (e.symm w))
      simpa only [e.apply_symm_apply] using h
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← hsets, card_map]

theorem graph_degree {n : ℕ} (H : Rail → SimpleGraph (Cube n)) (color : Cube n → Bool)
    (v : Cube (n+2)) : (graph H color).degree v = (H (view v).2).degree (view v).1 + 1 := by
  calc
    (graph H color).degree v = (PairPadding.graph H color).degree ((rails n) v) :=
      degree_comap_equiv (rails n) (PairPadding.graph H color) v
    _ = (H (view v).2).degree (view v).1 + 1 :=
      PairPadding.graph_degree H color _ _

def parity {n : ℕ} (v : Cube n) : Bool :=
  decide ((∑ i, (v i).toNat) % 2 = 1)

theorem parity_flip {n : ℕ} (v : Cube n) (i : Fin n) : parity v ≠ parity (flip v i) := by
  let r := ∑ j ∈ univ.erase i, (v j).toNat
  have hold : (∑ j, (v j).toNat) = r + (v i).toNat :=
    (sum_erase_add (s := univ) (fun j => (v j).toNat) (mem_univ i)).symm
  have hrest : (∑ j ∈ univ.erase i, ((flip v i) j).toNat) = r := by
    apply sum_congr rfl
    intro j hj
    simp [flip, (mem_erase.mp hj).1]
  have hnew : (∑ j, ((flip v i) j).toNat) = r + (!v i).toNat := by
    have h := (sum_erase_add (s := univ) (fun j => ((flip v i) j).toNat) (mem_univ i)).symm
    rw [hrest] at h
    exact h.trans (by simp [flip])
  unfold parity
  rw [hold, hnew]
  by_cases h : (r + (v i).toNat) % 2 = 1
  · have h' : (r + (!v i).toNat) % 2 ≠ 1 := by
      cases hv : v i <;> simp_all <;> omega
    simp [h, h']
  · have h' : (r + (!v i).toNat) % 2 = 1 := by
      cases hv : v i <;> simp_all <;> omega
    simp [h, h']

theorem parity_proper {n : ℕ} {H : SimpleGraph (Cube n)} (hH : H ≤ hypercube n)
    {v w} (e : H.Adj v w) : parity v ≠ parity w := by
  obtain ⟨i,rfl⟩ := hypercube_adj_iff_exists_flip.mp (hH e)
  exact parity_flip v i

theorem graph_free {n : ℕ} (H : Rail → SimpleGraph (Cube n)) (hH : ∀ y, H y ≤ hypercube n)
    (hf : ∀ y, ¬ cycleGraph 4 ⊑ H y) : ¬ cycleGraph 4 ⊑ graph H parity := by
  apply (PairPadding.squareFree_iff _).mp
  have free := PairPadding.graph_square_free H parity
    (fun y => (PairPadding.squareFree_iff _).mpr (hf y))
    (fun y _ _ e => parity_proper (hH y) e)
  intro a b c d hac hbd hab hbc hcd hda
  exact free (view a) (view b) (view c) (view d)
    (fun h => hac ((rails n).injective h)) (fun h => hbd ((rails n).injective h))
    hab hbc hcd hda

theorem centered_degree {n : ℕ} (H : Rail → SimpleGraph (Cube n)) (v : Cube (n+2)) :
    2 * ((graph H parity).degree v : ℤ) - ((n+2 : ℕ) : ℤ) =
      2 * ((H (view v).2).degree (view v).1 : ℤ) - (n : ℤ) := by
  rw [graph_degree]
  push_cast
  ring

end MathFleet.W58.CanonicalPairPadding

#print axioms MathFleet.W58.CanonicalPairPadding.graph_le
#print axioms MathFleet.W58.CanonicalPairPadding.graph_degree
#print axioms MathFleet.W58.CanonicalPairPadding.graph_free
#print axioms MathFleet.W58.CanonicalPairPadding.centered_degree
