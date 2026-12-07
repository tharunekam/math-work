import FormalConjecturesForMathlib.Combinatorics.Additive.Convolution
import Mathlib.Combinatorics.Additive.Energy

open Finset AdditiveCombinatorics
open scoped Pointwise

namespace Erdos28.FinsetCollision

/-- Count signed differences with their ordered summands. -/
def differenceRep (T : Finset ℕ) (h : ℤ) : ℕ :=
  ((T ×ˢ T).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = h)).card

theorem sumRep_pair_card (T : Finset ℕ) (s : ℕ) :
    sumRep (T : Set ℕ) s =
      ((T ×ˢ T).filter (fun p : ℕ × ℕ => p.1+p.2=s)).card := by
  classical
  rw [sumRep_def]
  congr 1
  ext ⟨a,b⟩
  simp only [Finset.mem_filter, Finset.mem_product,
    Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_coe]
  tauto

theorem energy_sumRep (T : Finset ℕ) (N : ℕ) (bound : ∀ a ∈ T, a ≤ N) :
    (∑ s ∈ Finset.Iic (2*N), sumRep (T : Set ℕ) s ^ 2) = Finset.addEnergy T T := by
  classical
  have sub : T + T ⊆ Finset.Iic (2*N) := by
    intro s hs
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hs
    have ha' := bound a ha
    have hb' := bound b hb
    exact Finset.mem_Iic.mpr (by omega)
  calc
    _ = ∑ s ∈ T+T, sumRep (T : Set ℕ) s ^ 2 := by
      symm
      apply Finset.sum_subset sub
      intro s _ hs
      have empty : ((T ×ˢ T).filter (fun p : ℕ × ℕ => p.1+p.2=s)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro p hp he
        have hpair := Finset.mem_product.mp hp
        exact hs (Finset.mem_add.mpr ⟨p.1,hpair.1,p.2,hpair.2,he⟩)
      simp [sumRep_pair_card,empty]
    _ = _ := by
      simp_rw [sumRep_pair_card]
      exact (Finset.addEnergy_eq_sum_sq' T T).symm

theorem energy_differenceRep (T : Finset ℕ) (N : ℕ) (bound : ∀ a ∈ T, a ≤ N) :
    Finset.addEnergy T T = ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), differenceRep T h ^ 2 := by
  classical
  let P := T ×ˢ T
  let G := (P ×ˢ P).filter
    (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.1.1 + z.2.1 = z.1.2 + z.2.2)
  let key := fun z : (ℕ × ℕ) × (ℕ × ℕ) => (z.1.1 : ℤ) - (z.1.2 : ℤ)
  let H := Finset.Icc (-(N : ℤ)) (N : ℤ)
  change G.card = ∑ h ∈ H, differenceRep T h ^ 2
  have maps : (G : Set ((ℕ × ℕ) × (ℕ × ℕ))).MapsTo key (H : Set ℤ) := by
    intro z hz
    have h1 := (Finset.mem_filter.mp hz).1
    have h2 := (Finset.mem_product.mp h1).1
    have h3 := Finset.mem_product.mp h2
    have ha := bound _ h3.1
    have hb := bound _ h3.2
    apply Finset.mem_Icc.mpr
    dsimp [key]
    omega
  calc
    G.card = ∑ h ∈ H, (G.filter (fun z => key z = h)).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      let L := P.filter (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = h)
      let R := P.filter (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = h)
      have same : G.filter (fun z => key z=h) = L ×ˢ R := by
        ext ⟨⟨a,b⟩,⟨c,d⟩⟩
        simp only [G,L,R,P,key,Finset.mem_filter,Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨hp,hq⟩,hs⟩,he⟩
          exact ⟨⟨hp,he⟩,⟨hq,by omega⟩⟩
        · rintro ⟨⟨hp,he⟩,⟨hq,he'⟩⟩
          exact ⟨⟨⟨hp,hq⟩,by omega⟩,he⟩
      have rev : R.card = L.card := by
        apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
        rintro ⟨a,b⟩
        simp [P,L,R,and_comm,and_left_comm,and_assoc]
      rw [same,Finset.card_product,rev,Nat.pow_two] <;> rfl

/-- The usual additive-energy identity over the full support of an arbitrary finite prefix. -/
theorem sumRep_differenceRep (T : Finset ℕ) (N : ℕ) (bound : ∀ a ∈ T, a ≤ N) :
    (∑ s ∈ Finset.Iic (2*N), sumRep (T : Set ℕ) s ^ 2) =
    ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), differenceRep T h ^ 2 :=
  (energy_sumRep T N bound).trans (energy_differenceRep T N bound)


theorem differenceRep_neg (T : Finset ℕ) (h : ℤ) :
    differenceRep T (-h) = differenceRep T h := by
  classical
  apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
  rintro ⟨a,b⟩
  change ((a,b) ∈ (T ×ˢ T).filter (fun p : ℕ × ℕ => (p.1 : ℤ)-(p.2 : ℤ) = -h)) ↔
      ((b,a) ∈ (T ×ˢ T).filter (fun p : ℕ × ℕ => (p.1 : ℤ)-(p.2 : ℤ) = h))
  simp only [Finset.mem_filter,Finset.mem_product]
  constructor <;> rintro ⟨⟨ha,hb⟩,hs⟩ <;> exact ⟨⟨hb,ha⟩,by omega⟩

theorem differenceRep_zero (T : Finset ℕ) : differenceRep T 0 = T.card := by
  classical
  have diag : (T ×ˢ T).filter (fun p : ℕ × ℕ => (p.1 : ℤ)-(p.2 : ℤ)=0)
      = T.image (fun a => (a,a)) := by
    ext ⟨a,b⟩
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_image]
    constructor
    · rintro ⟨⟨ha,_⟩,h⟩
      have hh : a=b := by omega
      subst b
      exact ⟨a,ha,rfl⟩
    · rintro ⟨x,hx,he⟩
      cases he
      exact ⟨⟨hx,hx⟩,by omega⟩
  unfold differenceRep
  rw [diag]
  exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)

theorem signed_energy_positive (T : Finset ℕ) (N : ℕ) :
    (∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), differenceRep T h ^ 2) =
      T.card ^ 2 + 2 * ∑ h ∈ Finset.Icc 1 N, differenceRep T (h : ℤ) ^ 2 := by
  classical
  induction N with
  | zero => simp [differenceRep_zero]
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
    rw [hi,hn,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_insert h3,
      differenceRep_neg,ih,Nat.mul_add]
    omega

theorem sumRep_positive_difference (T : Finset ℕ) (N : ℕ) (bound : ∀ a ∈ T, a ≤ N) :
    (∑ s ∈ Finset.Iic (2*N), sumRep (T : Set ℕ) s ^ 2) =
      T.card ^ 2 + 2 * ∑ h ∈ Finset.Icc 1 N, differenceRep T (h : ℤ) ^ 2 :=
  (sumRep_differenceRep T N bound).trans (signed_energy_positive T N)

#print axioms sumRep_positive_difference

#print axioms sumRep_differenceRep

end Erdos28.FinsetCollision
