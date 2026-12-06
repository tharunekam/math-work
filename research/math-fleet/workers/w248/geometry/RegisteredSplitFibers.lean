import CentralSign

open scoped MatrixGroups
open OMA.S_mo_515077
open CayleyGrowth.CentralSign

namespace CayleyGrowth.RegisteredSplitFibers

/-- A translation-only spelling reduces to a single directed power of no larger length. -/
theorem pure_power {G : Type*} [Group G] (t : G) (w : List G)
    (letters : ∀ x ∈ w, x = t ∨ x = t⁻¹) :
    ∃ k ≤ w.length, w.prod = t^k ∨ w.prod = (t⁻¹)^k := by
  induction w with
  | nil => exact ⟨0, Nat.le_refl _, Or.inl (by simp)⟩
  | cons a w ih =>
    have ha := letters a (by simp)
    obtain ⟨k, hk, eq | eq⟩ := ih (fun x hx => letters x (List.mem_cons_of_mem _ hx))
    · rcases ha with ha | ha
      · refine ⟨k+1, by simpa using hk, Or.inl ?_⟩
        simp only [List.prod_cons, ha, eq, pow_succ']
      · cases k with
        | zero => exact ⟨1, by simp, Or.inr (by simp [ha,eq])⟩
        | succ j =>
          refine ⟨j, by simp at hk ⊢; omega, Or.inl ?_⟩
          simp [List.prod_cons,ha,eq,pow_succ',←mul_assoc]
    · rcases ha with ha | ha
      · cases k with
        | zero => exact ⟨1, by simp, Or.inl (by simp [ha,eq])⟩
        | succ j =>
          refine ⟨j, by simp at hk ⊢; omega, Or.inr ?_⟩
          simp [List.prod_cons,ha,eq,pow_succ',←mul_assoc]
      · refine ⟨k+1, by simpa using hk, Or.inr ?_⟩
        simp only [List.prod_cons,ha,eq,pow_succ']

private theorem represented_power {n : ℕ} (a : SL(2,ZMod n)) (ha : a ∈ generators n)
    (k : ℕ) : HasWordOfLength n (a^k) k := by
  refine ⟨List.replicate k a, by simp, ?_, by simp⟩
  intro x hx
  have eq : x = a := (List.mem_replicate.mp hx).2
  simpa only [eq] using ha

theorem negate_in_two {n k : ℕ} {g : SL(2,ZMod n)}
    (hw : HasWordOfLength n g k) : HasWordOfLength n (-g) (k+2) := by
  let r := CentralSign.rotation n
  have hr : r ∈ generators n := by simp [r, CentralSign.rotation, generators]
  have inv : r⁻¹ = -r := rotation_inv n
  have one : r * (-r) = 1 := by rw [←inv]; simp
  have sq : r*r = -(1 : SL(2,ZMod n)) := by
    simpa only [mul_neg, neg_neg] using congrArg (fun y : SL(2,ZMod n) => -y) one
  obtain ⟨w,len,letters,prod⟩ := hw
  refine ⟨w ++ [r,r], by simp [len], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact letters _ hx
    · have eq : x = r := by simpa using hx
      simpa only [eq] using hr
  · simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one,prod,sq,mul_neg]

def Below (n d : ℕ) (g : SL(2,ZMod n)) : Prop :=
  ∃ j < d, HasWordOfLength n g j

/-- At an actual sign split, its shorter lift is one of four explicit translations
at the two immediately preceding lengths of the registered alphabet. -/
theorem shorter_lift_four {n d : ℕ} {g : SL(2,ZMod n)}
    (low : Below n d g) (high : ¬Below n d (-g)) :
    g = (translation n)^(d-1) ∨ g = ((translation n)⁻¹)^(d-1) ∨
    g = (translation n)^(d-2) ∨ g = ((translation n)⁻¹)^(d-2) := by
  obtain ⟨j,hj,w,len,letters,prod⟩ := low
  have noRot : ¬ (rotation n ∈ w ∨ (rotation n)⁻¹ ∈ w) := by
    intro rot
    exact high ⟨j,hj,neg_word_of_mem_rotation n g j w len letters prod rot⟩
  have pure (x : SL(2,ZMod n)) (hx : x ∈ w) : x = translation n ∨ x = (translation n)⁻¹ := by
    have h := letters x hx
    change x ∈ ({rotation n, (rotation n)⁻¹, translation n, (translation n)⁻¹} :
      Set (SL(2,ZMod n))) at h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with he|he|he|he
    · exact False.elim (noRot (Or.inl (he ▸ hx)))
    · exact False.elim (noRot (Or.inr (he ▸ hx)))
    · exact Or.inl he
    · exact Or.inr he
  obtain ⟨k,hk,eq⟩ := pure_power (translation n) w pure
  rw [prod] at eq
  have wk : HasWordOfLength n g k := by
    rcases eq with he | he
    · rw [he]; exact represented_power _ (by simp [translation,generators]) k
    · rw [he]; exact represented_power _ (by simp [translation,generators]) k
  have kbound : d ≤ k+2 := by
    by_contra! h
    exact high ⟨k+2,h,negate_in_two wk⟩
  have casesK : k=d-1 ∨ k=d-2 := by omega
  rcases casesK with he | he
  · rw [he] at eq
    exact eq.elim Or.inl (fun h => Or.inr (Or.inl h))
  · rw [he] at eq
    exact Or.inr (Or.inr eq)

end CayleyGrowth.RegisteredSplitFibers

#print axioms CayleyGrowth.RegisteredSplitFibers.pure_power
#print axioms CayleyGrowth.RegisteredSplitFibers.negate_in_two
#print axioms CayleyGrowth.RegisteredSplitFibers.shorter_lift_four
