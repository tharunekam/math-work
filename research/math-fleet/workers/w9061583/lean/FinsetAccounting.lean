import FinsetCollision

open Finset AdditiveCombinatorics

namespace Erdos28.FinsetCollision

theorem sumRep_mass (T : Finset ℕ) (N : ℕ) (bound : ∀ a ∈ T, a ≤ N) :
    (∑ s ∈ Finset.Iic (2*N), sumRep (T : Set ℕ) s) = T.card ^ 2 := by
  classical
  let P := T ×ˢ T
  have maps : (P : Set (ℕ × ℕ)).MapsTo (fun p => p.1 + p.2) (Finset.Iic (2*N) : Finset ℕ) := by
    intro p hp
    have ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have ha' := bound _ ha
    have hb' := bound _ hb
    exact Finset.mem_Iic.mpr (by omega)
  simp_rw [sumRep_pair_card]
  have h := Finset.card_eq_sum_card_fiberwise maps
  calc
    _ = P.card := h.symm
    _ = _ := by simp [P,Nat.pow_two]

theorem sumRep_parity (T : Finset ℕ) (s : ℕ) :
    sumRep (T : Set ℕ) s % 2 = (T.filter (fun a => a+a=s)).card := by
  classical
  let P := (T ×ˢ T).filter (fun p : ℕ × ℕ => p.1+p.2=s)
  let U := P.filter (fun p => p.1 < p.2)
  let V := P.filter (fun p => p.2 < p.1)
  let D := P.filter (fun p => p.1 = p.2)
  have part : U ∪ V ∪ D = P := by
    ext p
    simp only [U,V,D,Finset.mem_union,Finset.mem_filter]
    by_cases hp : p ∈ P
    · simp [hp]; omega
    · simp [hp]
  have duv : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro p pu pv
    have h := (Finset.mem_filter.mp pu).2
    have j := (Finset.mem_filter.mp pv).2
    omega
  have dud : Disjoint (U ∪ V) D := by
    apply Finset.disjoint_left.mpr
    intro p pu pd
    have h := (Finset.mem_filter.mp pd).2
    rcases Finset.mem_union.mp pu with h1 | h2
    · have j := (Finset.mem_filter.mp h1).2; omega
    · have j := (Finset.mem_filter.mp h2).2; omega
  have rev : U.card = V.card := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a,b⟩
    change (a,b) ∈ U ↔ (b,a) ∈ V
    simp only [U,V,P,Finset.mem_filter,Finset.mem_product]
    simp [Nat.add_comm,and_comm,and_left_comm,and_assoc]
  have dia : D = (T.filter (fun a => a+a=s)).image (fun a => (a,a)) := by
    ext ⟨a,b⟩
    simp only [D,P,Finset.mem_filter,Finset.mem_product,Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨ha,_⟩,hs⟩,rfl⟩
      exact ⟨a,⟨ha,hs⟩,rfl⟩
    · rintro ⟨t,⟨ht,hs⟩,he⟩
      cases he
      exact ⟨⟨⟨ht,ht⟩,hs⟩,rfl⟩
  have cD : D.card = (T.filter (fun a => a+a=s)).card := by
    rw [dia]
    exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
  have cle : (T.filter (fun a => a+a=s)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have total : P.card = U.card + V.card + D.card := by
    calc
      P.card = (U ∪ V ∪ D).card := congrArg Finset.card part.symm
      _ = _ := by rw [Finset.card_union_of_disjoint dud,Finset.card_union_of_disjoint duv]
  rw [sumRep_pair_card]
  change P.card % 2 = _
  omega

theorem sumRep_odd_mass (T : Finset ℕ) (N : ℕ) (bound : ∀ a ∈ T, a ≤ N) :
    (∑ s ∈ Finset.Iic (2*N), sumRep (T : Set ℕ) s % 2) = T.card := by
  classical
  simp_rw [sumRep_parity]
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro x hx
  exact Finset.mem_Iic.mpr (by have h := bound x hx; omega)

private theorem fiber_weight {α β : Type*} [DecidableEq β]
    (P : Finset α) (H : Finset β) (key : α → β) (f : β → ℤ)
    (maps : ∀ p ∈ P, key p ∈ H) :
    (∑ p ∈ P, f (key p)) =
      ∑ h ∈ H, f h * ((P.filter (fun p => key p=h)).card : ℤ) := by
  classical
  calc
    _ = ∑ h ∈ H, ∑ p ∈ P.filter (fun p => key p=h), f (key p) :=
      (Finset.sum_fiberwise_of_maps_to maps (fun p => f (key p))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      calc
        _ = ∑ p ∈ P.filter (fun p => key p=h), f h := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem sum_kernel (T : Finset ℕ) (N : ℕ) (bound : ∀ a ∈ T, a ≤ N) (f : ℕ → ℤ) :
    (∑ p ∈ T ×ˢ T, f (p.1+p.2)) =
      ∑ s ∈ Finset.Iic (2*N), f s * (sumRep (T : Set ℕ) s : ℤ) := by
  classical
  simp_rw [sumRep_pair_card]
  apply fiber_weight
  intro p hp
  have ⟨ha,hb⟩ := Finset.mem_product.mp hp
  have ha' := bound _ ha
  have hb' := bound _ hb
  exact Finset.mem_Iic.mpr (by omega)

theorem signed_even_sum (N : ℕ) (g : ℤ → ℤ) (evenG : ∀ h, g (-h) = g h) :
    (∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g h) =
      g 0 + 2 * ∑ h ∈ Finset.Icc 1 N, g (h : ℤ) := by
  classical
  induction N with
  | zero => simp
  | succ n ih =>
    have hi : Finset.Icc (-((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ) =
        insert ((n+1 : ℕ) : ℤ) (insert (-((n+1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext x; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    have hn : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    have h1 : ((n+1 : ℕ) : ℤ) ∉ insert (-((n+1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    have h2 : -((n+1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have h3 : n+1 ∉ Finset.Icc 1 n := by simp
    rw [hi,hn,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_insert h3,evenG,ih]
    omega

theorem difference_kernel (T : Finset ℕ) (N : ℕ) (bound : ∀ a ∈ T, a ≤ N) (f : ℕ → ℤ) :
    (∑ p ∈ T ×ˢ T, f ((p.1 : ℤ)-(p.2 : ℤ)).natAbs) =
      (T.card : ℤ)*f 0 + 2*∑ h ∈ Finset.Icc 1 N, f h*(differenceRep T (h : ℤ) : ℤ) := by
  classical
  let H := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let g := fun h : ℤ => f h.natAbs * (differenceRep T h : ℤ)
  have maps : ∀ p ∈ T ×ˢ T, (p.1 : ℤ)-(p.2 : ℤ) ∈ H := by
    intro p hp
    have ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have ha' := bound _ ha
    have hb' := bound _ hb
    apply Finset.mem_Icc.mpr
    omega
  calc
    _ = ∑ h ∈ H, g h :=
      fiber_weight _ H (fun p : ℕ × ℕ => (p.1 : ℤ)-(p.2 : ℤ)) (fun h => f h.natAbs) maps
    _ = g 0 + 2 * ∑ h ∈ Finset.Icc 1 N, g (h : ℤ) :=
      signed_even_sum N g (fun h => by simp [g,differenceRep_neg])
    _ = _ := by simp [g,differenceRep_zero,mul_comm]


/-- Finite sum and signed-difference accounting on a fixed prefix, with integer test functions. -/
theorem integerCore (T : Finset ℕ) (N : ℕ) (bound : ∀ a ∈ T, a ≤ N) :
    (∑ s ∈ Finset.Iic (2*N), sumRep (T : Set ℕ) s) = T.card^2 ∧
    (∑ s ∈ Finset.Iic (2*N), sumRep (T : Set ℕ) s % 2) = T.card ∧
    (∑ s ∈ Finset.Iic (2*N), sumRep (T : Set ℕ) s ^ 2) =
      T.card^2 + 2 * ∑ h ∈ Finset.Icc 1 N, differenceRep T (h : ℤ) ^ 2 ∧
    (∀ f : ℕ → ℤ, (∑ p ∈ T ×ˢ T, f (p.1+p.2)) =
      ∑ s ∈ Finset.Iic (2*N), f s * (sumRep (T : Set ℕ) s : ℤ)) ∧
    (∀ f : ℕ → ℤ, (∑ p ∈ T ×ˢ T, f ((p.1 : ℤ)-(p.2 : ℤ)).natAbs) =
      (T.card : ℤ)*f 0 + 2*∑ h ∈ Finset.Icc 1 N, f h*(differenceRep T (h : ℤ) : ℤ)) :=
  ⟨sumRep_mass T N bound, sumRep_odd_mass T N bound, sumRep_positive_difference T N bound,
    sum_kernel T N bound, difference_kernel T N bound⟩

#print axioms integerCore

#print axioms sumRep_mass
#print axioms sumRep_odd_mass
#print axioms sum_kernel
#print axioms difference_kernel

end Erdos28.FinsetCollision
