import PatternRestriction
import CoverageRows

namespace Erdos132.Coverage
open Erdos132.PatternRestriction

/-- Keep the newly added last site fixed when relabelling its parent. -/
def extendPerm {n : Nat} (v : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (v i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (v.symm i).castSucc)
  left_inv i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[simp] theorem extend_last {n : Nat} (v : Equiv.Perm (Fin n)) :
    extendPerm v (Fin.last n) = Fin.last n := by
  unfold extendPerm
  change Fin.lastCases (motive := fun _ => Fin (n+1)) (Fin.last n)
    (fun j => (v j).castSucc) (Fin.last n) = Fin.last n
  exact Fin.lastCases_last

@[simp] theorem extend_old {n : Nat} (v : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm v i.castSucc = (v i).castSucc := by
  unfold extendPerm
  change Fin.lastCases (motive := fun _ => Fin (n+1)) (Fin.last n)
    (fun j => (v j).castSucc) i.castSucc = (v i).castSucc
  exact Fin.lastCases_castSucc i

def addRow {n : Nat} (c : Colouring n 4) (r : Fin n → Fin 4) : Colouring (n+1) 4 :=
  fun i j => Fin.lastCases (Fin.lastCases 0 r j)
    (fun a => Fin.lastCases (r a) (fun b => label c a b) j) i

private theorem label_commute {n k : Nat} (d : Colouring n k) (i j : Fin n) :
    label d i j = label d j i := by rw [label, label, min_comm i j, max_comm i j]

private theorem addRow_symmetric {n : Nat} (c : Colouring n 4) (r : Fin n → Fin 4)
    (i j : Fin (n+1)) : addRow c r i j = addRow c r j i := by
  refine Fin.lastCases ?_ (fun a => ?_) i <;>
    refine Fin.lastCases ?_ (fun b => ?_) j <;> simp [addRow, label_commute]

private theorem addRow_label {n : Nat} (c : Colouring n 4) (r : Fin n → Fin 4)
    (i j : Fin (n+1)) : label (addRow c r) i j = addRow c r i j := by
  by_cases hij : i ≤ j
  · simp only [label, min_eq_left hij, max_eq_right hij]
  · have hji : j ≤ i := (lt_of_not_ge hij).le
    simpa only [label, min_eq_right hji, max_eq_left hji] using addRow_symmetric c r j i

/-- After the parent is brought to its representative, the new site's edges give
one of the enumerated numerical rows. The embeddings here have equal site size. -/
theorem extend_parent {n : Nat} (c : Colouring n 4) (d : Colouring (n+1) 4)
    (v : Equiv.Perm (Fin n)) (u : Equiv.Perm (Fin 4))
    (onParent : ∀ i j, i ≠ j →
      label d (v i).castSucc (v j).castSucc = u (label c i j)) :
    ∃ row : Fin (4^n), Nonempty (Embedding (addRow c (fun i => digit row i.val)) d) := by
  let r : Fin n → Fin 4 := fun i => u.symm (label d (v i).castSucc (Fin.last n))
  refine ⟨⟨encodeRow n r, encodeRow_lt n r⟩, ?_⟩
  change Nonempty (Embedding (addRow c (fun i => digit (encodeRow n r) i.val)) d)
  rw [show (fun i => digit (encodeRow n r) i.val) = r from funext (digit_encodeRow n r)]
  refine ⟨⟨(extendPerm v).toEmbedding, u.toEmbedding, ?_⟩⟩
  change ∀ i j, i ≠ j → label d (extendPerm v i) (extendPerm v j) = u (label (addRow c r) i j)
  intro i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · intro j
    refine Fin.lastCases ?_ (fun b => ?_) j
    · exact fun h => (h rfl).elim
    · intro _
      simp only [extend_last, extend_old, addRow_label, addRow, Fin.lastCases_last, Fin.lastCases_castSucc]
      simpa only [r, Equiv.apply_symm_apply] using label_commute d (Fin.last n) (v b).castSucc
  · intro j
    refine Fin.lastCases ?_ (fun b => ?_) j
    · intro _
      simp [addRow_label, addRow, r]
    · intro h
      simp only [extend_old, addRow_label, addRow, Fin.lastCases_castSucc]
      exact onParent a b (fun e => h (congrArg Fin.castSucc e))

end Erdos132.Coverage

#print axioms Erdos132.Coverage.extend_parent
