import CubicInverseCore

namespace E138Regularity.Higher

open Finset OMA.AP4Counting
open scoped Pointwise

private theorem map_multiset_label_sum {G H K : Type*} [AddCommMonoid H]
    [AddCommMonoid K] (l : H →+ K) (f : G → H) (s : Multiset G) :
    l ((s.map f).sum) = (s.map (fun x => l (f x))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Summing labels over the same physical input gives a vertical element of
the original vector-valued graph; this survives a later scalar restriction. -/
theorem equal_input_vector_defect {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (A : Finset G) (f : G → H) (k : ℕ)
    (s t : Multiset G) (hsA : ∀ x ∈ s, x ∈ A) (htA : ∀ x ∈ t, x ∈ A)
    (hs : s.card = k) (ht : t.card = k) (heq : s.sum = t.sum) :
    (s.map f).sum - (t.map f).sum ∈
      horizontalFiber (k • finiteGraph A f - k • finiteGraph A f) 0 := by
  have hsm : ∀ z ∈ s.map (fun x => (x, f x)), z ∈ finiteGraph A f := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact (mem_finiteGraph _ _ _ _).mpr ⟨hsA x hx, rfl⟩
  have htm : ∀ z ∈ t.map (fun x => (x, f x)), z ∈ finiteGraph A f := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact (mem_finiteGraph _ _ _ _).mpr ⟨htA x hx, rfl⟩
  have hsg := multiset_sum_mem_nsmul _ _ hsm
  have htg := multiset_sum_mem_nsmul _ _ htm
  rw [Multiset.card_map, hs, multiset_paired_sum] at hsg
  rw [Multiset.card_map, ht, multiset_paired_sum] at htg
  apply (mem_horizontalFiber _ _ _).mpr
  have hp : (s.sum, (s.map f).sum) - (t.sum, (t.map f).sum) =
      (0, (s.map f).sum - (t.map f).sum) := by
    apply Prod.ext
    · change s.sum - t.sum = 0
      rw [heq, sub_self]
    · rfl
  exact Finset.mem_sub.mpr ⟨_, hsg, _, htg, hp⟩

/-- Scalar Freiman equality lifts without any loss of its original support
or of its order, if the scalar functional detects the short vertical defects. -/
theorem scalar_freiman_lifts_on_vector_graph {G H K : Type*} [AddCommGroup G]
    [AddCommGroup H] [AddCommGroup K] [DecidableEq G] [DecidableEq H]
    (A C : Finset G) (hCA : C ⊆ A) (f : G → H) (l : H →+ K) (k : ℕ)
    (detect : ∀ v ∈ horizontalFiber (k • finiteGraph A f - k • finiteGraph A f) 0,
      l v = 0 → v = 0)
    (scalar : IsAddFreimanHom k (C : Set G) Set.univ (fun x => l (f x))) :
    IsAddFreimanHom k (C : Set G) Set.univ f := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
  intro s t hsC htC hs ht heq
  have hd := equal_input_vector_defect A f k s t
    (fun _ hx => hCA (hsC hx)) (fun _ hx => hCA (htC hx)) hs ht heq
  apply sub_eq_zero.mp
  apply detect _ hd
  rw [map_sub, map_multiset_label_sum, map_multiset_label_sum, sub_eq_zero]
  exact scalar.map_sum_eq_map_sum (s := s) (t := t) hsC htC hs ht heq

end E138Regularity.Higher
