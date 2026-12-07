import RamseyModuleMatrix

namespace Erdos77Shell

open Finset SimpleGraph Erdos77Modules

private theorem free_attach {O W : Type*} (G : SimpleGraph O) (H : SimpleGraph W)
    (touch : O → Prop) (k : ℕ) (outside : G.CliqueFree (k+1)) (inside : H.CliqueFree k)
    (indep : ∀ x y,touch x → touch y → ¬ G.Adj x y) :
    (attach G H touch).CliqueFree (k+1) := by
  classical
  intro C hit
  have left : G.IsClique (C.toLeft : Set O) := by
    intro x hx y hy ne
    exact hit.isClique (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
      (fun eq => ne (Sum.inl.inj eq))
  have right : H.IsClique (C.toRight : Set W) := by
    intro x hx y hy ne
    exact hit.isClique (Finset.mem_toRight.mp hx) (Finset.mem_toRight.mp hy)
      (fun eq => ne (Sum.inr.inj eq))
  have inBound : C.toRight.card<k := by
    by_contra! big
    exact (SimpleGraph.CliqueFree.mono big inside) C.toRight ⟨right,rfl⟩
  have size := C.card_toLeft_add_card_toRight
  have goalSize := hit.card_eq
  by_cases h : C.toRight.Nonempty
  · obtain ⟨v,hv⟩ := h
    have picked (x : O) (hx : x∈C.toLeft) : touch x :=
      hit.isClique (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp hv) (by simp)
    have one : C.toLeft.card≤1 := Finset.card_le_one.mpr (by
      intro x hx y hy
      by_contra neq
      exact indep x y (picked x hx) (picked y hy) (left hx hy neq))
    omega
  · have zero : C.toRight.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    exact outside C.toLeft ⟨left,by omega⟩

def attachesRed {A B : Type*} : A⊕B → Prop := Sum.elim (fun _ => True) (fun _ => False)

/-- Every row/column admissible matrix extends the old graph by the
entire blue and red outsider cliques, preserving both new caps. -/
theorem saturated_matrix_attach {A B W : Type*} [Fintype A] [Fintype B]
    (F : A → B → Prop) (H : SimpleGraph W)
    (oldR : H.CliqueFree (Fintype.card B)) (oldB : Hᶜ.CliqueFree (Fintype.card A))
    (rows : ∀ a,∃ b,¬F a b) (cols : ∀ b,∃ a,F a b) :
    (attach (shell F) H attachesRed).CliqueFree (Fintype.card B+1) ∧
    (attach (shell F) H attachesRed)ᶜ.CliqueFree (Fintype.card A+1) := by
  constructor
  · apply free_attach (shell F) H attachesRed _ ((shell_red_iff F).mpr rows) oldR
    rintro (a|a) (b|b) <;> simp [attachesRed,shell]
  · rw [compl_attach]
    apply free_attach (shell F)ᶜ Hᶜ (fun x => ¬attachesRed x) _ ((shell_blue_iff F).mpr cols) oldB
    rintro (a|a) (b|b) <;> simp [attachesRed,shell,SimpleGraph.compl_adj]

/-- Equality case of the 2k uniform-outsider bound, using a perfect
matching between the two outsider classes and any old avoiding graph. -/
theorem matching_attach_free {W : Type*} (H : SimpleGraph W) (k : ℕ) (hk : 2≤k)
    (oldR : H.CliqueFree k) (oldB : Hᶜ.CliqueFree k) :
    (attach (shell (fun i j : Fin k => i=j)) H attachesRed).CliqueFree (k+1) ∧
    (attach (shell (fun i j : Fin k => i=j)) H attachesRed)ᶜ.CliqueFree (k+1) := by
  classical
  letI : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hk)
  have row (i : Fin k) : ∃ j : Fin k, i≠j := by obtain ⟨j,h⟩ := exists_ne i; exact ⟨j,h.symm⟩
  have result := saturated_matrix_attach (fun i j : Fin k => i=j) H
    (by simpa using oldR) (by simpa using oldB) row (fun j => ⟨j,rfl⟩)
  simpa using result

/-- The homogeneous lift alone gives the 2k diagonal increment. The
stronger unrestricted 4k increment is proved in Tatarević's work. -/
theorem matching_diagonal_increment (k : ℕ) (hk : 2≤k) :
    diagonalRamsey k+2*k≤diagonalRamsey (k+1) := by
  classical
  obtain ⟨H,oldR,oldB⟩ := Erdos77Bounds.exists_critical_graph (k:=k) (by omega)
  let T := attach (shell (fun i j : Fin k => i=j)) H attachesRed
  have valid := matching_attach_free H k hk oldR oldB
  have small : Fintype.card ((Fin k⊕Fin k)⊕Fin (diagonalRamsey k-1))<diagonalRamsey (k+1) := by
    by_contra! large
    exact Erdos77Bounds.diagonalRamsey_property_of_card (k+1) large T valid
  have positive := Erdos77Bounds.le_diagonalRamsey k
  simp only [Fintype.card_sum,Fintype.card_fin] at small
  omega

end Erdos77Shell

#print axioms Erdos77Shell.saturated_matrix_attach
#print axioms Erdos77Shell.matching_attach_free
#print axioms Erdos77Shell.matching_diagonal_increment
