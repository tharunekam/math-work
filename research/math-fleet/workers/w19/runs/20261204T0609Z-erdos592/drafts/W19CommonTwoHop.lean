/- SPDX-License-Identifier: Apache-2.0 -/
import W19PrincipalResidual

namespace W19CommonTwoHop
open Ordinal Set W19PrincipalResidual
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- Remove the sets of vertices without a two-edge walk from each center. -/
def retain (G : SimpleGraph V) (R : Set V) : List V → Set V → Set V
  | [], T => T
  | v :: L, T => retain G R L (T \ residual G R (R ∩ G.neighborSet v))

theorem retain_full {a : Ordinal.{u}} (hV : typeLT V = ω^a)
    (G : SimpleGraph V) (R : Set V) (L : List V)
    (small : ∀ v ∈ L, typeLT (residual G R (R ∩ G.neighborSet v)) < typeLT V)
    (T : Set V) (full : typeLT T = typeLT V) :
    typeLT (retain G R L T) = typeLT V := by
  induction L generalizing T with
  | nil => exact full
  | cons v L ih =>
    exact ih (fun w hw => small w (List.mem_cons_of_mem v hw)) _
      ((W19NeighborhoodPruning.delete_small hV T (full.trans hV) _
        ((small v (by simp)).trans_eq hV)).trans hV.symm)

omit [LinearOrder V] [WellFoundedLT V] in
theorem mem_retain (G : SimpleGraph V) (R : Set V) (L : List V)
    (T : Set V) (y : V) : y ∈ retain G R L T ↔
    y ∈ T ∧ ∀ v ∈ L, y ∉ residual G R (R ∩ G.neighborSet v) := by
  induction L generalizing T with
  | nil => simp [retain]
  | cons v L ih =>
    rw [retain, ih]
    simp only [Set.mem_sdiff, List.mem_cons]
    constructor
    · rintro ⟨⟨hy,hv⟩,hL⟩
      refine ⟨hy,fun w hw => ?_⟩
      rcases hw with rfl | hw
      · exact hv
      · exact hL w hw
    · rintro ⟨hy,h⟩
      exact ⟨⟨hy,h v (Or.inl rfl)⟩, fun w hw => h w (Or.inr hw)⟩

theorem localized [Countable V] [Nonempty V] {γ : Ordinal.{u}}
    (nz : γ ≠ 0) (hV : typeLT V = ω^(ω^γ))
    (G : SimpleGraph V) (free : G.CliqueFree 3) (S : Set V)
    (full : typeLT S = typeLT V)
    (no : ∀ I ⊆ S, G.IsIndepSet I → typeLT I ≠ typeLT V) :
    ∃ R ⊆ S, typeLT R = typeLT V ∧ ∃ H ⊆ R,
      typeLT H = typeLT V ∧ typeLT (R \ H : Set V) < typeLT V ∧
      ∀ (L : List V), (∀ v ∈ L, v ∈ H) →
      ∀ T ⊆ R, typeLT T = typeLT V →
      typeLT {y : V | y ∈ T ∧ ∀ v ∈ L, ∃ x ∈ R, G.Adj v x ∧ G.Adj x y} = typeLT V := by
  classical
  obtain ⟨R,hRS,hR,θ,hθ,stop⟩ := localize hV G S full no
  let H := high G R θ
  have hHR : H ⊆ R := fun _ hv => hv.1
  have low : typeLT (R \ H : Set V) < typeLT V :=
    low_small nz hV hθ G R (fun I hi => no I (hi.trans hRS))
  have eq : R \ (R \ H) = H := by
    ext x
    constructor
    · rintro ⟨hx,hn⟩
      by_contra bad
      exact hn ⟨hx,bad⟩
    · intro hx
      exact ⟨hHR hx,fun hn => hn.2 hx⟩
  have hH : typeLT H = typeLT V := by
    rw [← eq]
    exact (W19NeighborhoodPruning.delete_small hV R (hR.trans hV) _
      (low.trans_eq hV)).trans hV.symm
  refine ⟨R,hRS,hR,H,hHR,hH,low,?_⟩
  intro L hL T hTR hT
  have small (v : V) (hv : v ∈ L) :
      typeLT (residual G R (R ∩ G.neighborSet v)) < typeLT V :=
    stop _ inter_subset_left
      (fun _ hx _ hy hne => G.isIndepSet_neighborSet_of_triangleFree free v hx.2 hy.2 hne)
      (hL v hv).2
  have hf := retain_full hV G R L small T hT
  have seteq : retain G R L T =
      {y : V | y ∈ T ∧ ∀ v ∈ L, ∃ x ∈ R, G.Adj v x ∧ G.Adj x y} := by
    ext y
    rw [mem_retain]
    constructor
    · rintro ⟨hy,hh⟩
      refine ⟨hy,fun v hv => ?_⟩
      by_contra! bad
      apply hh v hv
      exact ⟨hTR hy,fun x hx => bad x hx.1 hx.2⟩
    · rintro ⟨hy,hh⟩
      refine ⟨hy,fun v hv hn => ?_⟩
      obtain ⟨x,hx,hvx,hxy⟩ := hh v hv
      exact hn.2 x ⟨hx,hvx⟩ hxy
  rwa [seteq] at hf

end W19CommonTwoHop
