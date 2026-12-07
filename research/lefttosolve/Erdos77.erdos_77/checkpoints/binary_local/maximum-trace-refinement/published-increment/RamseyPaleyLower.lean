import RamseyPaleyActual

namespace Erdos77PaleyLovasz

def PentCode : ℕ → Type
  | 0 => Unit
  | 1 => Fin 2
  | n+2 => Fin 5 × PentCode n

instance pentFintype : (n : ℕ) → Fintype (PentCode n)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype (Fin 2))
  | n+2 => by
    letI : Fintype (PentCode n) := pentFintype n
    exact inferInstanceAs (Fintype (Fin 5 × PentCode n))

def firstValue (i : Fin 2) : Fin 5 := 2 * (i.val : Fin 5)

def pentWord : (n : ℕ) → PentCode n → Fin n → Fin 5
  | 0, _ => Fin.elim0
  | 1, a => fun _ => firstValue a
  | n+2, (a,t) => Fin.cons a (Fin.cons (2*a) (pentWord n t))

private theorem single_clean : ∀ a b : Fin 2, a ≠ b →
    ¬compatible (.inl (firstValue a)) (.inl (firstValue b)) := by decide +kernel

private theorem pair_clean : ∀ a b : Fin 5, a ≠ b →
    ¬compatible (.inl a) (.inl b) ∨ ¬compatible (.inl (2*a)) (.inl (2*b)) := by decide +kernel

private theorem pent_separated : ∀ (n : ℕ) (a b : PentCode n), a ≠ b →
    ∃ i, ¬compatible (.inl (pentWord n a i)) (.inl (pentWord n b i))
  | 0, a, b, h => False.elim (h (Subsingleton.elim (a : Unit) b))
  | 1, a, b, h => ⟨0, single_clean a b h⟩
  | n+2, (a,u), (b,v), h => by
    by_cases hab : a = b
    · subst b
      have hne : u ≠ v := fun huv => h (congrArg (Prod.mk a) huv)
      obtain ⟨i,hi⟩ := pent_separated n u v hne
      exact ⟨i.succ.succ, by simpa [pentWord] using hi⟩
    · obtain ha | hb := pair_clean a b hab
      · exact ⟨0, by simpa [pentWord] using ha⟩
      · exact ⟨(0 : Fin (n+1)).succ, by simpa [pentWord] using hb⟩

private theorem count_pent : ∀ n : ℕ,
    2 * Real.sqrt 5 ^ n ≤ Real.sqrt 5 * (Fintype.card (PentCode n) : ℝ)
  | 0 => by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
    have h' := Real.sqrt_nonneg (5:ℝ)
    simpa [PentCode] using (show 2 ≤ Real.sqrt 5 by nlinarith)
  | 1 => by simp [PentCode, mul_comm]
  | n+2 => by
    have h := mul_le_mul_of_nonneg_left (count_pent n) (show (0:ℝ) ≤ 5 by norm_num)
    have h5 := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
    simp only [PentCode, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
      pow_add, h5]
    linarith

abbrev Message (s : ℕ) := (p : Mask s) × PentCode (Fintype.card (Active p))

noncomputable def transmit {s : ℕ} (u : Message s) (i : Fin s) : Letter :=
  match h : u.1 i with
  | none => .inl (pentWord _ u.2 (Fintype.equivFin (Active u.1) ⟨i,h⟩))
  | some a => .inr a

private theorem tx_tag {s : ℕ} (u : Message s) (i : Fin s) :
    tag (transmit u i) = u.1 i := by
  cases h : u.1 i <;> simp [transmit, h, tag]

private theorem tx_rim {s : ℕ} {p : Mask s} (u : PentCode (Fintype.card (Active p)))
    (j : Fin (Fintype.card (Active p))) :
    transmit ⟨p,u⟩ ((Fintype.equivFin (Active p)).symm j).val = .inl (pentWord _ u j) := by
  have hi := ((Fintype.equivFin (Active p)).symm j).property
  simp [transmit, hi]

private theorem compatible_tag {a b : Letter} (h : compatible a b) : tag a = tag b := by
  cases a <;> cases b <;> simp_all [tag, compatible]

private theorem tx_separates {s : ℕ} (u v : Message s) (hne : u ≠ v) :
    ∃ i, ¬ compatible (transmit u i) (transmit v i) := by
  obtain ⟨p,u⟩ := u
  obtain ⟨q,v⟩ := v
  by_cases h : p = q
  · subst q
    have huv : u ≠ v := fun he => hne (congrArg (Sigma.mk p) he)
    obtain ⟨j,hj⟩ := pent_separated _ u v huv
    exact ⟨((Fintype.equivFin (Active p)).symm j).val, by simpa only [tx_rim] using hj⟩
  · obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
      by_contra! hh
      exact h (funext hh)
    refine ⟨i, fun hc => hi ?_⟩
    simpa only [tx_tag] using compatible_tag hc

private theorem tx_injective {s : ℕ} : Function.Injective (@transmit s) := by
  intro u v h
  by_contra hne
  obtain ⟨i,hi⟩ := tx_separates u v hne
  have hc : ∀ a : Letter, compatible a a := by intro a; cases a <;> simp [compatible]
  apply hi
  rw [congrFun h i]
  exact hc _

open scoped BigOperators

theorem quotient_lower (s : ℕ) : ∃ S : Finset (Fin s → Letter), separated S ∧
    2 * (2 + Real.sqrt 5)^s ≤ Real.sqrt 5 * (S.card : ℝ) := by
  classical
  let S := (Finset.univ : Finset (Message s)).image transmit
  have hcard : S.card = ∑ p : Mask s, Fintype.card (PentCode (Fintype.card (Active p))) := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ tx_injective, Finset.card_univ,
      Fintype.card_sigma]
  refine ⟨S, ?_, ?_⟩
  · intro x hx y hy hne
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact tx_separates u v (fun h => hne (congrArg transmit h))
  · have hs : ∑ p : Mask s, Real.sqrt 5 ^ Fintype.card (Active p) = (2+Real.sqrt 5)^s :=
      sum_pattern_weights s
    rw [← hs, hcard, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => count_pent _)

end Erdos77PaleyLovasz

#print axioms Erdos77PaleyLovasz.quotient_lower
