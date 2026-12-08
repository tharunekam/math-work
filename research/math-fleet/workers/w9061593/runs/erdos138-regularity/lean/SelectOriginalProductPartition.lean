import SelectPositiveOriginalBox

open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- Independently enumerating horizontal and height cells produces an
actual product enumeration, even if the surviving marked sites are
arbitrarily correlated. Some nonempty physical cell attains the full
original ambient density. -/
theorem select_original_product_partition {X Y I J : Type*}
    [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (u : I → ℕ) (v : J → ℕ) (hu : ∀ i, 0<u i) (hv : ∀ j, 0<v j)
    (x : (i : I) → Fin (u i) → X) (y : (j : J) → Fin (v j) → Y)
    (xb : Function.Bijective (fun z : (i : I) × Fin (u i) => x z.1 z.2))
    (yb : Function.Bijective (fun z : (j : J) × Fin (v j) => y z.1 z.2))
    (S : Finset (X × Y)) {δ : ℝ} (positive : 0<δ)
    (mass : δ*((Fintype.card X*Fintype.card Y:ℕ):ℝ)≤S.card) :
    ∃ i j, let kept := univ.filter (fun z : Fin (u i) × Fin (v j) => (x i z.1,y j z.2) ∈ S)
      kept.Nonempty ∧ δ*((u i*v j:ℕ):ℝ)≤kept.card := by
  classical
  let C (b : I × J) := Fin (u b.1) × Fin (v b.2)
  let e : ((b : I × J) × C b) ≃ (((i : I) × Fin (u i)) × ((j : J) × Fin (v j))) :=
    { toFun := fun s => (⟨s.1.1,s.2.1⟩,⟨s.1.2,s.2.2⟩)
      invFun := fun w => ⟨(w.1.1,w.2.1),w.1.2,w.2.2⟩
      left_inv := by rintro ⟨⟨i,j⟩,a,b⟩; rfl
      right_inv := by rintro ⟨⟨i,a⟩,j,b⟩; rfl }
  let ex := Equiv.ofBijective (fun z : (i : I) × Fin (u i) => x z.1 z.2) xb
  let ey := Equiv.ofBijective (fun z : (j : J) × Fin (v j) => y z.1 z.2) yb
  let put (s : (b : I × J) × C b) := (x s.1.1 s.2.1,y s.1.2 s.2.2)
  have bij : Function.Bijective put := (e.trans (Equiv.prodCongr ex ey)).bijective
  have total : δ*(Fintype.card (X × Y):ℝ)≤S.card := by simpa only [Fintype.card_prod] using mass
  obtain ⟨⟨i,j⟩,count⟩ := select_positive_original_box C put bij S total
  let kept := univ.filter (fun z : Fin (u i) × Fin (v j) => (x i z.1,y j z.2) ∈ S)
  have dense : δ*((u i*v j:ℕ):ℝ)≤kept.card := by
    simpa only [C,put,kept,Fintype.card_prod,Fintype.card_fin] using count
  have volume : 0<((u i*v j:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hu i) (hv j)
  have nonempty : 0<(kept.card:ℝ) := (mul_pos positive volume).trans_le dense
  exact ⟨i,j,card_pos.mp (by exact_mod_cast nonempty),dense⟩

end E138Regularity.PhysicalProbeSampling
