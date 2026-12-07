import FleetHelpers.CliqueTransversalLoad

namespace FleetHelpers.CliqueTransversalDual
open Finset FleetHelpers.ApexTransversal FleetHelpers.CliqueTransversalLoad
variable {V : Type*} [Fintype V] [DecidableEq V]

def loadOn (K : Finset (Finset V)) (w : Finset V → ℝ) (P : Finset V) : ℝ :=
  ∑ Q∈K, if P ⊆ Q then w Q else 0

omit [Fintype V] in
theorem weightedCover (K D : Finset (Finset V)) (w : Finset V → ℝ)
    (nonneg : ∀ Q∈K, 0 ≤ w Q) (hit : ∀ Q∈K, ∃ P∈D, P⊆Q) :
    ∑ Q∈K,w Q ≤ ∑ P∈D,loadOn K w P := by
  calc
    _ ≤ ∑ Q∈K,∑ P∈D, if P⊆Q then w Q else 0 := by
      apply Finset.sum_le_sum
      intro Q hQ
      obtain ⟨P,hP,sub⟩ := hit Q hQ
      have pos : ∀ P∈D, 0 ≤ (if P⊆Q then w Q else 0) := by
        intro T _
        split_ifs <;> simp [nonneg Q hQ]
      have one := Finset.single_le_sum (f:=fun T : Finset V => if T⊆Q then w Q else 0) pos hP
      simpa [sub] using one
    _ = _ := Finset.sum_comm

theorem dualBound (F : Finset (Finset V)) (r k : Nat) (rk : r≤k)
    (w : Finset V → ℝ) (L : ℝ) (hw : ∀ Q∈cliques F r k, 0≤w Q)
    (cap : ∀ P∈ground (V:=V) r, loadOn (cliques F r k) w P ≤ L) :
    ∑ Q∈cliques F r k,w Q ≤ (deficit F r k rk : ℝ)*L := by
  classical
  obtain ⟨D,sub,size,h⟩ := minBudget F r k rk
  have hits : ∀ Q∈cliques F r k, ∃ P∈D, P⊆Q := by
    intro Q hQ
    obtain ⟨n,full⟩ := (memCliques F r k Q).mp hQ
    obtain ⟨P,hp,hd⟩ := h Q n full
    exact ⟨P,hd,(mem_powersetCard.mp hp).1⟩
  calc
    _ ≤ ∑ P∈D, loadOn (cliques F r k) w P := weightedCover _ D w hw hits
    _ ≤ ∑ _P∈D,L := Finset.sum_le_sum fun P hP => cap P (sub hP)
    _ = _ := by simp [size]

theorem oldCliqueCount (F : Finset (Finset V)) (r k : Nat) (u : F.IsUniform (r+1)) :
    (Fintype.card V).choose k ≤ (cliques F r k).card +
      ((Fintype.card V).choose (r+1)-F.card)*((Fintype.card V)-(r+1)).choose (k-(r+1)) := by
  classical
  let U := ground (V:=V) k
  let D := ground (V:=V) (r+1) \ F
  let bad := U \ cliques F r k
  have inU : cliques F r k ⊆ U := fun Q h => (mem_filter.mp h).1
  have inGround : F ⊆ ground (V:=V) (r+1) :=
    fun P h => mem_powersetCard.mpr ⟨subset_univ _,u P h⟩
  have badUnif : bad.IsUniform k := fun Q h => (mem_powersetCard.mp (mem_sdiff.mp h).1).2
  have cover : ∀ Q∈bad, ∃ P∈D, P⊆Q := by
    intro Q hQ
    obtain ⟨qs,nq⟩ := mem_sdiff.mp hQ
    have nh : ¬ Q.powersetCard (r+1) ⊆ F := fun h => nq (mem_filter.mpr ⟨qs,h⟩)
    obtain ⟨P,hp,missing⟩ := Finset.not_subset.mp nh
    obtain ⟨sub,n⟩ := mem_powersetCard.mp hp
    exact ⟨P,mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,n⟩,missing⟩,sub⟩
  have sizes : D.card=(Fintype.card V).choose (r+1)-F.card := by
    rw [show D.card = (ground (V:=V) (r+1)).card-F.card from card_sdiff_of_subset inGround]
    simp [ground]
  have bound : bad.card ≤ D.card*((Fintype.card V)-(r+1)).choose (k-(r+1)) := by
    calc
      _ ≤ ∑ P∈D,(through bad P).card := coverCount _ D cover
      _ ≤ ∑ _P∈D,((Fintype.card V)-(r+1)).choose (k-(r+1)) := by
        apply Finset.sum_le_sum
        intro P hp
        exact throughBound bad P (r+1) k badUnif (mem_powersetCard.mp (mem_sdiff.mp hp).1).2
      _ = _ := by simp
  have nbad : bad.card=U.card-(cliques F r k).card := card_sdiff_of_subset inU
  have nk : U.card=(Fintype.card V).choose k := by simp [U,ground]
  rw [sizes] at bound
  omega

theorem incidenceTradeoff (F : Finset (Finset V)) (r k : Nat) (rk : r≤k) (u : F.IsUniform (r+1)) :
    (Fintype.card V).choose k ≤ deficit F r k rk * ((Fintype.card V)-r).choose (k-r) +
      ((Fintype.card V).choose (r+1)-F.card)*((Fintype.card V)-(r+1)).choose (k-(r+1)) :=
  (oldCliqueCount F r k u).trans (Nat.add_le_add_right (capacity F r k rk) _)

end FleetHelpers.CliqueTransversalDual
