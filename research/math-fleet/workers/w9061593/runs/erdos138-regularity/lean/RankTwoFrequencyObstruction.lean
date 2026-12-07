import Mathlib

namespace E138Regularity.Higher
open Finset
open Classical

/-- In a two-digit block with sufficient spacing and no modular wrap,
equality of six input sums determines the second digit sum. The same
argument applies to any sums satisfying the displayed bounds. -/
theorem low_high_digits_unique {p L x y x' y' : ℕ}
    (positive : 0<L) (low : x<L) (low' : x'<L)
    (raw : x+L*y<p) (raw' : x'+L*y'<p)
    (eq : (x+L*y)%p=(x'+L*y')%p) : x=x' ∧ y=y' := by
  rw [Nat.mod_eq_of_lt raw,Nat.mod_eq_of_lt raw'] at eq
  have ld (a b : ℕ) (h : a<L) : (a+L*b)%L=a := by simp [Nat.add_mod,Nat.mod_eq_of_lt h]
  have digits := congrArg (fun z : ℕ => z%L) eq
  rw [ld _ _ low,ld _ _ low'] at digits
  subst x'
  have product := Nat.add_left_cancel eq
  refine ⟨rfl,le_antisymm ?_ ?_⟩
  · by_contra! no
    have lt := Nat.mul_lt_mul_of_pos_left no positive
    omega
  · by_contra! no
    have lt := Nat.mul_lt_mul_of_pos_left no positive
    omega

private theorem cast_digit_injective {n p : ℕ} [NeZero p] (inside : n≤p)
    (x y : Fin n) (e : ((x.val:ℕ):ZMod p)=(y.val:ℕ)) : x=y := by
  have nat := congrArg ZMod.val e
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (x.isLt.trans_le inside),
    Nat.mod_eq_of_lt (y.isLt.trans_le inside)] at nat
  exact Fin.ext nat

/-- On the block (i,j) ↦ i+Lj, the second-digit predictor j agrees with
any scalar affine map at at most n of the n² input pairs. -/
theorem rank_two_block_affine_agreement {p n : ℕ} [Fact p.Prime] (L : ℕ) (inside : n≤p)
    (c b : ZMod p) :
    ((univ : Finset (Fin n×Fin n)).filter (fun z =>
      c*((z.1.val:ZMod p)+(L:ZMod p)*(z.2.val:ZMod p))+b=(z.2.val:ZMod p))).card ≤ n := by
  classical
  let S := (univ : Finset (Fin n×Fin n)).filter (fun z =>
    c*((z.1.val:ZMod p)+(L:ZMod p)*(z.2.val:ZMod p))+b=(z.2.val:ZMod p))
  have hits (a : Fin n×Fin n) (h : a∈S) :
      c*((a.1.val:ZMod p)+(L:ZMod p)*(a.2.val:ZMod p))+b=(a.2.val:ZMod p) := (mem_filter.mp h).2
  change S.card ≤ n
  by_cases zero : c=0
  · have inj : Set.InjOn Prod.fst (S : Set (Fin n×Fin n)) := by
      intro a ha d hd first
      have A := hits a ha
      have D := hits d hd
      simp only [zero,zero_mul,zero_add] at A D
      exact Prod.ext first (cast_digit_injective inside _ _ (A.symm.trans D))
    calc
      S.card = (S.image Prod.fst).card := (card_image_of_injOn inj).symm
      _ ≤ n := by simpa only [Fintype.card_fin] using card_le_univ (S.image Prod.fst)
  · have inj : Set.InjOn Prod.snd (S : Set (Fin n×Fin n)) := by
      intro a ha d hd second
      have A := hits a ha
      have D := hits d hd
      change a.2=d.2 at second
      rw [second] at A
      refine Prod.ext (cast_digit_injective inside _ _ ?_) second
      apply mul_left_cancel₀ zero
      linear_combination A-D
    calc
      S.card = (S.image Prod.snd).card := (card_image_of_injOn inj).symm
      _ ≤ n := by simpa only [Fintype.card_fin] using card_le_univ (S.image Prod.snd)

end E138Regularity.Higher
