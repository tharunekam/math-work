import ResidueCollisions
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Modular moment counting for B₃ sets

The fourth-order collision bound can be written without a floor after scaling by the modulus.
The positive threefold sum has at most six ordered representatives at each integer, yielding a
uniform pointwise bound for its residue distribution at every modulus.
-/

namespace Erdos41.ResidueCollisions

open Finset

/-- Multiplying the raw fourth moment by the modulus removes the floor. Division by
`m⁴`, for `m = #P > 0`, gives the finite energy bound in probability normalization. -/
theorem scaled_fourth_collision_count {A : Set ℕ} (hA : NtupleCondition A 3)
    (P : Finset ℕ) (N q : ℕ) (hP : ∀ x ∈ P, x ∈ A ∧ x ≤ N) :
    q * (∑ d ∈ P, ((P ×ˢ (P ×ˢ P)).filter
      (fun p : Triple => shiftedValue N p % q = (N+d) % q)).card) ≤
    2*q*P.card^3 + (6*N + 2*q)*P.card := by
  have hd := Nat.mul_div_le (3*N) q
  calc
    _ ≤ q*(P.card*(2*P.card^2 + 2*(3*N/q+1))) :=
      Nat.mul_le_mul_left q (fourth_collision_count hA P N q hP)
    _ = 2*q*P.card^3 + (2*(q*(3*N/q)) + 2*q)*P.card := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right P.card (by omega)) _

/-- A fixed positive integer triple sum has at most six ordered representations.
Repeated summands are included, with no assumption that the six permutations differ. -/
theorem positive_triple_fiber_le_six {A : Set ℕ} (hA : NtupleCondition A 3)
    (F : Finset Triple) (v : ℕ) (hF : ∀ p ∈ F, p.1 ∈ A ∧ p.2.1 ∈ A ∧ p.2.2 ∈ A ∧
      p.1 + p.2.1 + p.2.2 = v) : F.card ≤ 6 := by
  classical
  rcases F.eq_empty_or_nonempty with he | ⟨t, ht⟩
  · simp [he]
  let l (p : Triple) : List ℕ := [p.1,p.2.1,p.2.2]
  have hsup (p : Triple) (hp : p ∈ F) : ∀ a ∈ (l p : Multiset ℕ), a ∈ A := by
    intro a ha
    obtain ⟨hx,hy,hz,_⟩ := hF p hp
    simp [l] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hf : F.card ≤ (l t).permutations.toFinset.card := by
    apply Finset.card_le_card_of_injOn l
    · intro p hp
      apply List.mem_toFinset.mpr
      apply List.mem_permutations.mpr
      apply Multiset.coe_eq_coe.mp
      apply hA _ _ (hsup p hp) (hsup t ht) (by simp [l]) (by simp [l])
      have hpv := (hF p hp).2.2.2
      have htv := (hF t ht).2.2.2
      simp [l]
      omega
    · rintro ⟨a,b,c⟩ _ ⟨x,y,z⟩ _ heq
      simpa [l] using heq
  refine hf.trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_permutations]
  change Nat.factorial 3 ≤ 6
  decide

/-- Counting positive triple sums in a residue class also gives the pointwise
bound for the threefold convolution, uniformly over all moduli. -/
theorem positive_residue_triple_count {A : Set ℕ} (hA : NtupleCondition A 3)
    (P : Finset ℕ) (N q r : ℕ) (hP : ∀ x ∈ P, x ∈ A ∧ x ≤ N) :
    ((P ×ˢ (P ×ˢ P)).filter (fun p : Triple => (p.1 + p.2.1 + p.2.2) % q = r)).card ≤
      6 * (3*N / q + 1) := by
  let value (p : Triple) := p.1 + p.2.1 + p.2.2
  let F := (P ×ˢ (P ×ˢ P)).filter (fun p => value p % q = r)
  let T := (Finset.range (3*N+1)).filter (fun n => n % q = r)
  have hcoords (p : Triple) (hp : p ∈ F) : p.1 ∈ P ∧ p.2.1 ∈ P ∧ p.2.2 ∈ P := by
    obtain ⟨hx,hyz⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact ⟨hx,(Finset.mem_product.mp hyz).1,(Finset.mem_product.mp hyz).2⟩
  have hmap : ∀ p ∈ F, value p ∈ T := by
    intro p hp
    obtain ⟨hx,hy,hz⟩ := hcoords p hp
    have hxN := (hP _ hx).2
    have hyN := (hP _ hy).2
    have hzN := (hP _ hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [value]; omega), (Finset.mem_filter.mp hp).2⟩
  calc
    F.card = ∑ v ∈ T, (F.filter (fun p => value p = v)).card := Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _v ∈ T, (6:ℕ) := by
      apply Finset.sum_le_sum
      intro v _
      apply positive_triple_fiber_le_six hA _ v
      intro p hp
      obtain ⟨hx,hy,hz⟩ := hcoords p (Finset.mem_filter.mp hp).1
      exact ⟨(hP _ hx).1,(hP _ hy).1,(hP _ hz).1,(Finset.mem_filter.mp hp).2⟩
    _ = 6*T.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (residue_card_le (3*N) q r)

/-- The sixth-order collision count for positive triples, scaled by the modulus. It counts
pairs of ordered triples whose sums agree modulo `q`. -/
theorem scaled_sixth_collision_count {A : Set ℕ} (hA : NtupleCondition A 3)
    (P : Finset ℕ) (N q : ℕ) (hq : 0 < q) (hP : ∀ x ∈ P, x ∈ A ∧ x ≤ N) :
    q * (∑ r ∈ Finset.range q, (((P ×ˢ (P ×ˢ P)).filter
      (fun p : Triple => (p.1 + p.2.1 + p.2.2) % q = r)).card)^2) ≤
      6*(3*N+q)*P.card^3 := by
  let T := P ×ˢ (P ×ˢ P)
  let value (p : Triple) := (p.1 + p.2.1 + p.2.2) % q
  let H (r : ℕ) := (T.filter (fun p => value p = r)).card
  let B := 6*(3*N/q+1)
  have hpoint (r : ℕ) : H r ≤ B := positive_residue_triple_count hA P N q r hP
  have hsum : (∑ r ∈ Finset.range q, H r) = P.card^3 := by
    have h : T.card = ∑ r ∈ Finset.range q, H r :=
      Finset.card_eq_sum_card_fiberwise (f := value) (s := T) (t := Finset.range q)
        (fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ hq))
    rw [← h]
    simp only [T, Finset.card_product]
    ring
  have hsquares : (∑ r ∈ Finset.range q, (H r)^2) ≤ B*P.card^3 := calc
    _ ≤ ∑ r ∈ Finset.range q, B * H r := by
      apply Finset.sum_le_sum
      intro r _
      simpa [pow_two] using Nat.mul_le_mul_right (H r) (hpoint r)
    _ = _ := by rw [← Finset.mul_sum, hsum]
  have hd := Nat.mul_div_le (3*N) q
  change q * (∑ r ∈ Finset.range q, (H r)^2) ≤ _
  calc
    _ ≤ q * (B * P.card^3) := Nat.mul_le_mul_left q hsquares
    _ = 6*(q*(3*N/q)+q)*P.card^3 := by dsimp [B]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hd q))

end Erdos41.ResidueCollisions
