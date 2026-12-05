import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The order-three quotient gives a quantitative obstruction to uniform differences.
All multiplicities and defects below are computed from the given finite set. -/

namespace W91.EisensteinCarry

def eisenstein (u v : ℤ) : ℤ := u ^ 2 - u * v + v ^ 2

section Colors

variable {α : Type*} [DecidableEq α]

def shade (A : Finset α) (c : α → Fin 3) (i : Fin 3) : Finset α :=
  A.filter fun a => c a = i

def samePairs (A : Finset α) (c : α → Fin 3) : Finset (α × α) :=
  (A ×ˢ A).filter fun p => c p.1 = c p.2

def residueNorm (A : Finset α) (c : α → Fin 3) : ℤ :=
  eisenstein ((shade A c 0).card - ((shade A c 2).card : ℤ))
    ((shade A c 1).card - ((shade A c 2).card : ℤ))

omit [DecidableEq α] in
theorem same_pairs_identity (A : Finset α) (c : α → Fin 3) :
    2 * residueNorm A c = 3 * ((samePairs A c).card : ℤ) - (A.card : ℤ) ^ 2 := by
  have htotal : A.card = ∑ i : Fin 3, (shade A c i).card :=
    Finset.card_eq_sum_card_fiberwise (f := c) (s := A) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
  have hf (i : Fin 3) :
      (samePairs A c).filter (fun p => c p.1 = i) = ((shade A c i) ×ˢ (shade A c i)) := by
    ext ⟨a, b⟩
    simp only [samePairs, shade, Finset.mem_filter, Finset.mem_product]
    grind
  have hsum : (samePairs A c).card =
      ∑ i : Fin 3, ((samePairs A c).filter (fun p => c p.1 = i)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => c p.1)
      (s := samePairs A c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  simp only [hf, Finset.card_product] at hsum
  simp [Fin.sum_univ_succ] at htotal hsum
  rw [htotal, hsum]
  push_cast
  unfold residueNorm eisenstein
  ring

end Colors

section Differences

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

def zeroFiber (π : G →+ ZMod 3) : Finset G := Finset.univ.filter fun d => π d = 0

def coloring (π : G →+ ZMod 3) (a : G) : Fin 3 := π a

/-- Excess over the ideal ordered-difference multiplicity, with the diagonal included. -/
def deficit (A : Finset G) (d : G) : ℤ :=
  (((A ×ˢ A).filter fun p => p.1 - p.2 = d).card : ℤ) -
    (1 + if d = 0 then (A.card : ℤ) - 1 else 0)

omit [Fintype G] in
theorem deficit_sum_on (A T : Finset G) (h0 : 0 ∈ T) :
    ∑ d ∈ T, deficit A d =
      (((A ×ˢ A).filter fun p => p.1 - p.2 ∈ T).card : ℤ) -
        (T.card : ℤ) - ((A.card : ℤ) - 1) := by
  have hcount :
      (∑ d ∈ T, ((((A ×ˢ A).filter fun p => p.1 - p.2 = d).card : ℕ) : ℤ)) =
        (((A ×ˢ A).filter fun p => p.1 - p.2 ∈ T).card : ℤ) := by
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) T
      (fun p => p.1 - p.2)
  simp only [deficit, Finset.sum_sub_distrib, Finset.sum_add_distrib, hcount]
  simp [h0]
  ring

/-- This applies to every finite additive group and every balanced quotient of order three. -/
theorem local_defect_identity (A : Finset G) (π : G →+ ZMod 3) (s : ℤ)
    (hsize : 3 * ((zeroFiber π).card : ℤ) =
      (A.card : ℤ) * ((A.card : ℤ) - 1) + 1 + 2 * s) :
    2 * (residueNorm A (coloring π) - ((A.card : ℤ) - 1 + s)) =
      3 * ∑ d ∈ zeroFiber π, deficit A d := by
  have hz : (0 : G) ∈ zeroFiber π := by simp [zeroFiber]
  have hp : (A ×ˢ A).filter (fun p => p.1 - p.2 ∈ zeroFiber π) =
      samePairs A (coloring π) := by
    unfold samePairs
    apply Finset.filter_congr
    intro p _
    change p.1 - p.2 ∈ (Finset.univ.filter fun d : G => π d = 0) ↔ π p.1 = π p.2
    simp [sub_eq_zero]
  rw [deficit_sum_on A _ hz, hp]
  nlinarith [same_pairs_identity A (coloring π)]

theorem deficit_sum_zero (A : Finset G)
    (hsize : (Fintype.card G : ℤ) = (A.card : ℤ) * ((A.card : ℤ) - 1) + 1) :
    ∑ d, deficit A d = 0 := by
  rw [deficit_sum_on A Finset.univ (by simp)]
  have hp : (A ×ˢ A).filter (fun p => p.1 - p.2 ∈ (Finset.univ : Finset G)) =
      (A ×ˢ A) := by simp
  rw [hp, Finset.card_product, Finset.card_univ, Nat.cast_mul]
  nlinarith

omit [AddGroup G] in
theorem twice_abs_subsum_le (T : Finset G) (z : G → ℤ) (ht : ∑ d, z d = 0) :
    2 * |∑ d ∈ T, z d| ≤ ∑ d, |z d| := by
  have hs := Finset.sum_compl_add_sum T z
  have hc : (∑ d ∈ Tᶜ, z d) = -(∑ d ∈ T, z d) := by linarith
  have h₂ := Finset.abs_sum_le_sum_abs z Tᶜ
  rw [hc, abs_neg] at h₂
  linarith [Finset.abs_sum_le_sum_abs z T,
    Finset.sum_compl_add_sum T (fun d => |z d|)]

/-- Quantitative obstruction at the natural modulus. -/
theorem natural_modulus_defect (A : Finset G) (π : G →+ ZMod 3)
    (hsize : (Fintype.card G : ℤ) = (A.card : ℤ) * ((A.card : ℤ) - 1) + 1)
    (hbalanced : 3 * ((zeroFiber π).card : ℤ) = Fintype.card G) :
    4 * |residueNorm A (coloring π) - ((A.card : ℤ) - 1)| ≤ 3 * ∑ d, |deficit A d| := by
  have hlocal := local_defect_identity A π 0 (by linarith)
  simp only [add_zero] at hlocal
  have hab := congrArg (fun t : ℤ => |t|) hlocal
  simp only [abs_mul] at hab
  norm_num at hab
  linarith [twice_abs_subsum_le (zeroFiber π) (deficit A) (deficit_sum_zero A hsize)]

end Differences

private theorem excludeMod (m n : ℕ) [NeZero m]
    (h : ∀ a b : ZMod m, a ^ 2 - a * b + b ^ 2 ≠ n) (u v : ℤ) :
    eisenstein u v ≠ (n : ℤ) := by
  intro he
  have hh := congrArg (Int.castRingHom (ZMod m)) he
  exact h (u : ZMod m) (v : ZMod m) (by simpa [eisenstein] using hh)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem avoid_eighty_six (u v : ℤ) :
    eisenstein u v ≠ 82 ∧ eisenstein u v ≠ 85 ∧ eisenstein u v ≠ 88 := by
  exact ⟨excludeMod 4 82 (by decide) u v, excludeMod 25 85 (by decide) u v,
    excludeMod 16 88 (by decide) u v⟩

/-- Every 86-point set in a 7311-element group with a balanced quotient of order three
has at least eight units of total ordered-difference defect. -/
theorem rank86_defect {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (π : G →+ ZMod 3) (hk : A.card = 86)
    (hm : Fintype.card G = 7311) (hker : (zeroFiber π).card = 2437) :
    8 ≤ ∑ d, |deficit A d| := by
  have hl := local_defect_identity A π 0 (by rw [hk, hker]; norm_num)
  have hb := natural_modulus_defect A π (by rw [hk, hm]; norm_num)
    (by rw [hker, hm]; norm_num)
  rw [hk] at hl hb
  norm_num at hl hb
  have ha := le_abs_self (residueNorm A (coloring π) - 85)
  have hn := neg_le_abs (residueNorm A (coloring π) - 85)
  have he : residueNorm A (coloring π) ≠ 82 ∧ residueNorm A (coloring π) ≠ 85 ∧
      residueNorm A (coloring π) ≠ 88 := avoid_eighty_six _ _
  omega

end W91.EisensteinCarry
