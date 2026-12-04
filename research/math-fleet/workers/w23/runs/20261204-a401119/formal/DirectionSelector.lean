import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

theorem involution_selector_bijection {T : Type*} [Fintype T] (f : T → T)
    (hf : Function.Involutive f) :
    ∃ J I : Finset T, (∀ j : ↥J, f j.val=j.val) ∧
      Function.Bijective (Sum.elim (fun j : ↥J => j.val)
        (fun p : ↥I × Bool => if p.2 then f p.1.val else p.1.val)) := by
  classical
  let rank : T → ℕ := fun x => ((Fintype.equivFin T) x).val
  have hin : Function.Injective rank := fun _ _ h =>
    (Fintype.equivFin T).injective (Fin.ext h)
  let J := Finset.univ.filter (fun x : T => f x=x)
  let I := Finset.univ.filter (fun x : T => rank x < rank (f x))
  have hJ (j : ↥J) : f j.val=j.val := (Finset.mem_filter.mp j.property).2
  have hI (i : ↥I) : rank i.val < rank (f i.val) := (Finset.mem_filter.mp i.property).2
  have hn (i : ↥I) : f i.val≠i.val := by
    intro e
    have h := hI i
    rw [e] at h
    exact (Nat.lt_irrefl _ h)
  have hJL (j : ↥J) (i : ↥I) : j.val≠i.val := by
    intro e
    exact hn i ((congrArg f e.symm).trans ((hJ j).trans e))
  have hJR (j : ↥J) (i : ↥I) : j.val≠f i.val := by
    intro e
    exact hJL j i ((hJ j).symm.trans ((congrArg f e).trans (hf i.val)))
  have hLR (i k : ↥I) : i.val≠f k.val := by
    intro e
    have h : rank (f k.val)<rank k.val := by
      calc
        rank (f k.val) = rank i.val := congrArg rank e.symm
        _ < rank (f i.val) := hI i
        _ = rank k.val := congrArg rank ((congrArg f e).trans (hf k.val))
    exact (Nat.not_lt_of_ge (hI k).le h)
  refine ⟨J,I,hJ,?_,?_⟩
  · rintro (j | ⟨i,b⟩) (k | ⟨l,c⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · cases c
      · exact (hJL j l h).elim
      · exact (hJR j l h).elim
    · cases b
      · exact (hJL k i h.symm).elim
      · exact (hJR k i h.symm).elim
    · cases b <;> cases c
      · have he : i=l := Subtype.ext h
        subst l
        rfl
      · exact (hLR i l h).elim
      · exact (hLR l i h.symm).elim
      · have he : i=l := Subtype.ext (hf.injective h)
        subst l
        rfl
  · intro x
    by_cases hx : f x=x
    · exact ⟨Sum.inl ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩,rfl⟩
    · by_cases hlt : rank x < rank (f x)
      · exact ⟨Sum.inr (⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt⟩⟩,false),rfl⟩
      · have hne : rank x≠rank (f x) := fun h => hx (hin h).symm
        have hr : rank (f x)<rank (f (f x)) := by rw [hf x]; omega
        exact ⟨Sum.inr (⟨f x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩,true),hf x⟩

theorem involution_trivial_of_three_label_capacity {T : Type*} [Fintype T] (f : T→T)
    (hf : Function.Involutive f)
    (hcapacity : ∀ J I : Finset T, (∀ j : ↥J, f j.val=j.val) →
      Function.Injective (Sum.elim (fun j : ↥J => j.val)
        (fun p : ↥I × Bool => if p.2 then f p.1.val else p.1.val)) →
      Nonempty ((↥J ⊕ (↥I × Fin 3)) ↪ T)) : ∀ x, f x=x := by
  classical
  obtain ⟨J,I,hJ,hB⟩ := involution_selector_bijection f hf
  obtain ⟨e⟩ := hcapacity J I hJ hB.1
  have h3 := Fintype.card_le_of_injective e e.injective
  have h2 := Fintype.card_congr (Equiv.ofBijective _ hB)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h3 h2
  have hz : Fintype.card ↥I=0 := by omega
  intro x
  obtain ⟨j | ⟨i,b⟩,h⟩ := hB.2 x
  · change j.val=x at h
    rw [←h,hJ j]
  · have hp : 0<Fintype.card ↥I := Fintype.card_pos_iff.mpr ⟨i⟩
    omega

end MathFleet.W23.A401119
