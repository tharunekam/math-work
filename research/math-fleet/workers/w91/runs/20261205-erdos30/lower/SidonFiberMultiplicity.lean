import SidonDerivativeHistogram
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace W91.SidonFiberMultiplicity

open W91.SidonDerivativeOmission W91.SidonDerivativeHistogram

def multiplicity {G H : Type*} [Fintype G] [DecidableEq H] (f : G → H) (z : H) : ℕ :=
  (Finset.univ.filter (fun x => f x = z)).card

/-- Count the two lowest nonconstant moments by splitting over occupied output fibers. -/
theorem first_moment {G H : Type*} [Fintype G] [DecidableEq H] (f : G → H) :
    (∑ z ∈ Finset.univ.image f, multiplicity f z) = Fintype.card G := by
  simpa only [multiplicity,Finset.card_univ] using
    (Finset.card_eq_sum_card_image f (Finset.univ : Finset G)).symm

theorem second_moment {G H : Type*} [Fintype G] [AddCommGroup H] [DecidableEq H] (f : G → H) :
    (∑ z ∈ Finset.univ.image f, multiplicity f z * multiplicity f z) =
    ∑ x : G, ∑ y : G, if f y-f x = 0 then (1 : ℕ) else 0 := by
  classical
  have hm (x : G) : multiplicity f (f x) =
      ∑ y : G, if f y-f x = 0 then (1 : ℕ) else 0 := by
    simp only [multiplicity,Finset.card_eq_sum_ones,Finset.sum_filter,sub_eq_zero]
  calc
    _ = ∑ z ∈ Finset.univ.image f, ∑ _y ∈ Finset.univ.filter (fun y => f y=z), multiplicity f z := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [Finset.sum_const, Nat.nsmul_eq_mul, multiplicity]
    _ = ∑ x : G, multiplicity f (f x) := Finset.sum_fiberwise_of_maps_to'
      (fun x (hx : x ∈ (Finset.univ : Finset G)) => Finset.mem_image_of_mem f hx) _
    _ = _ := Finset.sum_congr rfl (fun x _ => hm x)

private theorem triple_le (n : ℕ) : 3*n ≤ n*n+2 := by
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  nlinarith [Nat.zero_le (n*n)]

private theorem equality_cases {n : ℕ} (h : 3*n = n*n+2) : n=1 ∨ n=2 := by
  by_contra hn
  push_neg at hn
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · omega
  nlinarith [Nat.zero_le (n*n)]

/-- A sharp support/multiplicity result from the two moments and an image bound. -/
theorem multiplicity_from_moments {H : Type*} [DecidableEq H] (S : Finset H) (c : H → ℕ)
    (k : ℕ) (hs : S.card ≤ k+1)
    (h1 : (∑ z ∈ S, c z) = 2*k+1) (h2 : (∑ z ∈ S, c z*c z) = 4*k+1) :
    S.card = k+1 ∧ (∀ z ∈ S, c z=1 ∨ c z=2) ∧ (S.filter (fun z => c z=1)).card = 1 := by
  classical
  have hle (z : H) (_ : z ∈ S) : 3*c z ≤ c z*c z+2 := triple_le _
  have hL : (∑ z ∈ S, 3*c z) = 3*(2*k+1) := by rw [← Finset.mul_sum,h1]
  have hR : (∑ z ∈ S, (c z*c z+2)) = 4*k+1+S.card*2 := by
    rw [Finset.sum_add_distrib,h2,Finset.sum_const,Nat.nsmul_eq_mul]
  have hbound := Finset.sum_le_sum hle
  rw [hL,hR] at hbound
  have hcard : S.card = k+1 := by omega
  have heq : (∑ z ∈ S, 3*c z) = ∑ z ∈ S, (c z*c z+2) := by rw [hL,hR,hcard]; omega
  have hpoint := (Finset.sum_eq_sum_iff_of_le hle).mp heq
  have hcases (z : H) (hz : z ∈ S) : c z=1 ∨ c z=2 := equality_cases (hpoint z hz)
  refine ⟨hcard,hcases,?_⟩
  have hon : (∑ z ∈ S, if c z=1 then (1 : ℕ) else 0) = (S.filter (fun z => c z=1)).card := by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  have htwo : (∑ z ∈ S, (c z+(if c z=1 then (1 : ℕ) else 0))) = ∑ _z ∈ S, (2 : ℕ) := by
    apply Finset.sum_congr rfl
    intro z hz
    obtain h | h := hcases z hz <;> simp [h]
  rw [Finset.sum_add_distrib,h1,hon,Finset.sum_const,Nat.nsmul_eq_mul,hcard] at htwo
  omega

/-- The image of every even-height complete Sidon graph consists of one singleton
fiber and one pair above every other occupied value. -/
theorem exact_even_multiplicity (k : ℕ) (f : ZMod (2*k+1) → ZMod (2*(k+1)))
    (hg : IsSidon (Set.range (fun x => (x,f x)))) :
    (Finset.univ.image f).card = k+1 ∧
    (∀ z ∈ Finset.univ.image f, multiplicity f z=1 ∨ multiplicity f z=2) ∧
    ((Finset.univ.image f).filter (fun z => multiplicity f z=1)).card = 1 := by
  have hsize : Fintype.card (ZMod (2*k+1))+1 = Fintype.card (ZMod (2*(k+1))) := by
    rw [ZMod.card,ZMod.card]
    omega
  apply multiplicity_from_moments _ _ k (image_card_le_half k f hg)
  · rw [first_moment,ZMod.card]
  · rw [second_moment,pair_count f hg hsize,total_zmod_even]
    have hn : (0 : ZMod (2*(k+1))) ≠ (k+1 : ℕ) := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_zero,ZMod.val_natCast_of_lt (show k+1 < 2*(k+1) by omega)] at hv
      omega
    simp only [if_neg hn,if_pos rfl,ZMod.card]
    omega

end W91.SidonFiberMultiplicity
