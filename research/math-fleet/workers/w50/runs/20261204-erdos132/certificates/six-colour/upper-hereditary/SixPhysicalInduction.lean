import PhysicalPrimaryCatalogue

namespace Erdos132.SixHereditary
open Erdos132.PatternRestriction
open Erdos132.PhysicalPrimaryCatalogue (Key Covers)
open Erdos132.ReflectedPattern (colour)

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

def addRow {n : Nat} (c : Colouring n 6) (r : Fin n → Fin 6) : Colouring (n+1) 6 :=
  fun i j => Fin.lastCases (Fin.lastCases 0 r j)
    (fun a => Fin.lastCases (r a) (fun b => label c a b) j) i

private theorem label_commute {n k : Nat} (d : Colouring n k) (i j : Fin n) :
    label d i j = label d j i := by rw [label, label, min_comm i j, max_comm i j]

private theorem addRow_symmetric {n : Nat} (c : Colouring n 6) (r : Fin n → Fin 6)
    (i j : Fin (n+1)) : addRow c r i j = addRow c r j i := by
  refine Fin.lastCases ?_ (fun a => ?_) i <;>
    refine Fin.lastCases ?_ (fun b => ?_) j <;> simp [addRow, label_commute]

private theorem addRow_label {n : Nat} (c : Colouring n 6) (r : Fin n → Fin 6)
    (i j : Fin (n+1)) : label (addRow c r) i j = addRow c r i j := by
  by_cases hij : i ≤ j
  · simp only [label, min_eq_left hij, max_eq_right hij]
  · have hji : j ≤ i := (lt_of_not_ge hij).le
    simpa only [label, min_eq_right hji, max_eq_left hji] using addRow_symmetric c r j i

/-- A parent with unused hue names still carries a permutation of the whole
six-slot palette, so rows involving fresh colours remain in the search. -/
theorem extend_parent {n : ℕ} (c : Colouring n 6) (d : Colouring (n+1) 6)
    (v : Equiv.Perm (Fin n)) (u : Equiv.Perm (Fin 6))
    (onParent : ∀ i j, i≠j → label d (v i).castSucc (v j).castSucc = u (label c i j)) :
    ∃ r : Fin n → Fin 6, Nonempty (Embedding (addRow c r) d) := by
  let r : Fin n → Fin 6 := fun i => u.symm (label d (v i).castSucc (Fin.last n))
  refine ⟨r,?_⟩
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


def Padded (n : ℕ) (key : Key) (bound : 0 < key.1 ∧ key.1 ≤ 6) : Colouring n 6 :=
  fun i j => Fin.castLE bound.2 (@colour n key.1 ⟨bound.1.ne'⟩ key.2 i j)

def Has {n : ℕ} (keys : List Key) (d : Colouring n 6) : Prop :=
  ∃ key ∈ keys, ∃ bound : 0 < key.1 ∧ key.1 ≤ 6,
    Nonempty (Embedding (Padded n key bound) d)

def Complete (n : ℕ) (keys : List Key) : Prop :=
  ∀ d : Colouring n 6, Realizable d → Has keys d

def full_to_active {n : ℕ} (key : Key) (bound : 0 < key.1 ∧ key.1 ≤ 6) :
    Embedding (fun i j : Fin n => @colour n key.1 ⟨bound.1.ne'⟩ key.2 i j)
      (Padded n key bound) where
  site := Function.Embedding.refl _
  colour := ⟨Fin.castLE bound.2,fun _ _ h=>Fin.ext (congrArg Fin.val h)⟩
  edges _ _ _ := rfl

theorem covers_of_complete {n : ℕ} {keys : List Key} (h : Complete n keys) :
    Covers n 6 keys := by
  intro d physical
  obtain ⟨key,member,bound,⟨e⟩⟩ := h d physical
  exact ⟨key,member,⟨bound.1.ne'⟩,⟨e.comp (full_to_active key bound)⟩⟩

/-- Deleting the last site is the first operation of the coverage induction. -/
def deleteLast {n : ℕ} (d : Colouring (n+1) 6) : Colouring n 6 :=
  fun i j => d i.castSucc j.castSucc

private theorem label_deleteLast {n : ℕ} (d : Colouring (n+1) 6) (i j : Fin n) :
    label (deleteLast d) i j = label d i.castSucc j.castSucc := by
  by_cases h : i ≤ j
  · have h' : i.castSucc ≤ j.castSucc := h
    simp only [label,deleteLast,min_eq_left h,max_eq_right h,min_eq_left h',max_eq_right h']
  · have h' : j ≤ i := (lt_of_not_ge h).le
    have h'' : j.castSucc ≤ i.castSucc := h'
    simp only [label,deleteLast,min_eq_right h',max_eq_left h',min_eq_right h'',max_eq_left h'']

def deletionEmbedding {n : ℕ} (d : Colouring (n+1) 6) : Embedding (deleteLast d) d where
  site := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  colour := Function.Embedding.refl _
  edges i j _ := (label_deleteLast d i j).symm

private noncomputable def permOfFinEmbedding {n : ℕ} (e : Fin n ↪ Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩


/-- A physical realized (n+1)-site word always arises as one of the rows
over its classified parent. All comparisons concern the actual real distances. -/
theorem step {n : ℕ} {old fresh : List Key} (parent : Complete n old)
    (classify : ∀ key∈old, ∀ h : 0<key.1 ∧ key.1≤6, ∀ r : Fin n → Fin 6,
      Realizable (addRow (Padded n key h) r) → Has fresh (addRow (Padded n key h) r)) :
    Complete (n+1) fresh := by
  intro d physical
  obtain ⟨key,member,bound,⟨oldMap⟩⟩ := parent (deleteLast d)
    (restrict_realization (deletionEmbedding d) physical)
  let v := permOfFinEmbedding oldMap.site
  let u := permOfFinEmbedding oldMap.colour
  have edges (i j : Fin n) (diff : i≠j) :
      label d (v i).castSucc (v j).castSucc = u (label (Padded n key bound) i j) := by
    change label d (oldMap.site i).castSucc (oldMap.site j).castSucc = _
    rw [← label_deleteLast]
    exact oldMap.edges i j diff
  obtain ⟨r,⟨normalized⟩⟩ := extend_parent (Padded n key bound) d v u edges
  obtain ⟨w,hw,hwBounds,⟨inside⟩⟩ := classify key member bound r
    (restrict_realization normalized physical)
  exact ⟨w,hw,hwBounds,⟨normalized.comp inside⟩⟩

end Erdos132.SixHereditary
#print axioms Erdos132.SixHereditary.extend_parent
#print axioms Erdos132.SixHereditary.covers_of_complete
#print axioms Erdos132.SixHereditary.step
