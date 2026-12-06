import Mathlib.Tactic

namespace FleetHelpers.SaturatedOrdinaryLink
variable {V : Type*}

def extend (H : V→V→V→Prop) (L : V→V→Prop) :
    Option V → Option V → Option V → Prop
  | some i,some j,some k => H i j k
  | none,some i,some j => L i j
  | some i,none,some j => L i j
  | some i,some j,none => L i j
  | _,_,_ => False

def blocked {X : Type*} (H : X→X→X→Prop) (i j k : X) :=
  ∃ w,w≠i ∧ w≠j ∧ w≠k ∧ H i j w ∧ H i k w ∧ H j k w

def saturated {X : Type*} (H : X→X→X→Prop) :=
  ∀ i j k,i≠j → i≠k → j≠k → ¬H i j k → blocked H i j k

def witness (H : V→V→V→Prop) (L : V→V→Prop) (i j : V) :=
  ∃ w,w≠i ∧ w≠j ∧ H i j w ∧ L i w ∧ L j w

theorem old_block (H : V→V→V→Prop) (L : V→V→Prop) (i j k : V) :
    blocked (extend H L) (some i) (some j) (some k) ↔
      blocked H i j k ∨ (L i j ∧ L i k ∧ L j k) := by
  constructor
  · rintro ⟨o,wi,wj,wk,f,g,p⟩
    cases o with
    | none => exact Or.inr ⟨f,g,p⟩
    | some w =>
      exact Or.inl ⟨w,fun z=>wi (congrArg some z),fun z=>wj (congrArg some z),
        fun z=>wk (congrArg some z),f,g,p⟩
  · rintro (⟨w,wi,wj,wk,f,g,p⟩|⟨f,g,p⟩)
    · exact ⟨some w,by simpa using wi,by simpa using wj,by simpa using wk,f,g,p⟩
    · exact ⟨none,by simp,by simp,by simp,f,g,p⟩

theorem new_first (H : V→V→V→Prop) (L : V→V→Prop) (i j : V) :
    blocked (extend H L) none (some i) (some j) ↔ witness H L i j := by
  constructor
  · rintro ⟨o,w0,wi,wj,f,g,p⟩
    cases o with
    | none => exact False.elim (w0 rfl)
    | some w => exact ⟨w,fun z=>wi (congrArg some z),fun z=>wj (congrArg some z),p,f,g⟩
  · rintro ⟨w,wi,wj,f,g,p⟩
    exact ⟨some w,by simp,by simpa using wi,by simpa using wj,g,p,f⟩

private theorem new_middle (H : V→V→V→Prop) (L : V→V→Prop) (i j : V) :
    witness H L i j → blocked (extend H L) (some i) none (some j) := by
  rintro ⟨w,wi,wj,f,g,p⟩
  exact ⟨some w,by simpa using wi,by simp,by simpa using wj,g,f,p⟩

private theorem new_last (H : V→V→V→Prop) (L : V→V→Prop) (i j : V) :
    witness H L i j → blocked (extend H L) (some i) (some j) none := by
  rintro ⟨w,wi,wj,f,g,p⟩
  exact ⟨some w,by simpa using wi,by simpa using wj,by simp,f,g,p⟩

/-- An ordinary child is saturated exactly when each addable old triple has
all three link pairs and each omitted link pair has a parent triangle witness.
With a tetrahedron-free parent and legal link, these are precisely the two
extra tests needed for inclusion-maximality. -/
theorem criterion (H : V→V→V→Prop) (L : V→V→Prop) :
    saturated (extend H L) ↔
      (∀ i j k,i≠j → i≠k → j≠k → ¬H i j k → ¬blocked H i j k →
        L i j ∧ L i k ∧ L j k) ∧
      (∀ i j,i≠j → ¬L i j → witness H L i j) := by
  constructor
  · intro all
    constructor
    · intro i j k ij ik jk miss add
      have b := all (some i) (some j) (some k) (by simpa using ij) (by simpa using ik)
        (by simpa using jk) miss
      exact ((old_block H L i j k).mp b).resolve_left add
    · intro i j ij miss
      have b := all none (some i) (some j) (by simp) (by simp) (by simpa using ij) miss
      exact (new_first H L i j).mp b
  · rintro ⟨force,repair⟩ o p q op oq pq missing
    cases o with
    | none =>
      cases p with
      | none => exact False.elim (op rfl)
      | some i =>
        cases q with
        | none => exact False.elim (oq rfl)
        | some j => exact (new_first H L i j).mpr (repair i j (by simpa using pq) missing)
    | some i =>
      cases p with
      | none =>
        cases q with
        | none => exact False.elim (pq rfl)
        | some j => exact new_middle H L i j (repair i j (by simpa using oq) missing)
      | some j =>
        cases q with
        | none => exact new_last H L i j (repair i j (by simpa using op) missing)
        | some k =>
          apply (old_block H L i j k).mpr
          by_cases b : blocked H i j k
          · exact Or.inl b
          · exact Or.inr (force i j k (by simpa using op) (by simpa using oq)
              (by simpa using pq) missing b)

end FleetHelpers.SaturatedOrdinaryLink
