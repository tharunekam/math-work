import W34ParitySquare
import W34TwoTorsion
import W34HallProduct

/-! # Order-two characters that separate the same pair force at most two torsion points -/

open scoped BigOperators

namespace W34SignRank

open W34HallProduct W34TwoTorsion W34ParitySquare

variable {C : Type*} [AddCommGroup C] [Fintype C] [DecidableEq C]

theorem sum_cond {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] (a : ℂ) :
    (∑ i : ι, if p i then a else 0)=((Finset.univ.filter p).card:ℂ)*a := by
  rw [← Finset.sum_filter]
  simp

theorem card_torsion_eq :
    Nat.card (torsion C 2)=(twoTorsionChars C).card := by
  classical
  let X := Finset.univ.filter (fun x : C => x+x=0)
  let Y := twoTorsionChars C
  have h : (X.card:ℂ)*(Fintype.card C:ℂ)=(Y.card:ℂ)*(Fintype.card C:ℂ) := by
    calc
      _ = ∑ x : C, ∑ χ : AddChar C ℂ, χ (x+x) := by
        simp only [AddChar.sum_apply_eq_ite,sum_cond,X]
      _ = ∑ χ : AddChar C ℂ, ∑ x : C, (χ+χ) x := by
        simp only [AddChar.map_add_eq_mul,AddChar.add_apply]
        exact Finset.sum_comm
      _ = _ := by simp only [AddChar.sum_eq_ite,sum_cond,Y,twoTorsionChars]
  have hn : X.card=Y.card := by
    exact_mod_cast mul_right_cancel₀ (show (Fintype.card C:ℂ)≠0 by exact_mod_cast Fintype.card_ne_zero) h
  change Nat.card {x : C // (2 : ℕ) • x = 0} = _
  rw [Nat.card_eq_fintype_card]
  calc
    _ = (Finset.univ.filter (fun x : C => (2:ℕ) • x=0)).card :=
      Fintype.card_subtype _
    _ = X.card := by simp only [X,two_nsmul]
    _ = _ := hn

omit [Fintype C] [DecidableEq C] in
theorem at_most_one (s t : C)
    (hop : ∀ χ : AddChar C ℂ, χ≠0 → χ+χ=0 → χ s≠χ t)
    {χ ψ : AddChar C ℂ} (hn : χ≠0) (hn' : ψ≠0) (h2 : χ+χ=0) (h2' : ψ+ψ=0) :
    χ=ψ := by
  have hsign (φ : AddChar C ℂ) (hn : φ≠0) (hd : φ+φ=0) : φ s= -(φ t) := by
    have h := hop φ hn hd
    rcases sign_value hd s with hs | hs <;> rcases sign_value hd t with ht | ht <;> simp_all
  by_contra he
  have hsum : χ+ψ≠0 := by
    intro h
    exact he ((eq_neg_of_add_eq_zero_left h).trans (eq_neg_of_add_eq_zero_left h2').symm)
  have hdouble : (χ+ψ)+(χ+ψ)=0 := by
    calc
      _ = (χ+χ)+(ψ+ψ) := by abel
      _ = 0 := by rw [h2,h2',zero_add]
  apply hop (χ+ψ) hsum hdouble
  simp only [AddChar.add_apply]
  rw [hsign χ hn h2,hsign ψ hn' h2']
  ring

theorem card_torsion_le_two (s t : C)
    (hop : ∀ χ : AddChar C ℂ, χ≠0 → χ+χ=0 → χ s≠χ t) : Nat.card (torsion C 2)≤2 := by
  classical
  rw [card_torsion_eq]
  by_cases h : ∃ ψ ∈ twoTorsionChars C, ψ≠0
  · obtain ⟨ψ,hψ,hn⟩ := h
    have hs : twoTorsionChars C ⊆ {0,ψ} := by
      intro χ hχ
      by_cases h0 : χ=0
      · simp [h0]
      · have he := at_most_one s t hop h0 hn (Finset.mem_filter.mp hχ).2 (Finset.mem_filter.mp hψ).2
        simp [he]
    exact (Finset.card_le_card hs).trans (by simp [Ne.symm hn])
  · have hs : twoTorsionChars C ⊆ {0} := by
      intro χ hχ
      have : χ=0 := by by_contra hh; exact h ⟨χ,hχ,hh⟩
      simp [this]
    exact (Finset.card_le_card hs).trans (by simp)

end W34SignRank
