import Bottoms
import AllWeights

open Finset

namespace OMA.W95.SimplePart

theorem remainder_of_phantom_bound (C : OMA.W95.SimplePart 167772161) (P : Finset ℕ)
    (hp : P ⊆ C.primes) (M : ℚ) (hm : 0 < M)
    (above : ∀x ∈ C.primes \ P, M < (x:ℚ))
    (hk : 2*((roots P).card:ℚ)+12 < M)
    (hphantom : ∑ x ∈ bottoms 167772161 (C.primes \ P) \ charged 167772161 (C.primes \ P),
      2/((x:ℚ)+1) ≤ 12/M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+12)) := by
  let X := C.primes \ P
  let B := bottoms 167772161 X
  let A := charged 167772161 X
  let K : ℚ := 2*((roots P).card:ℚ)+12
  let loss := fun (x : ℕ) => 2/((x:ℚ)+1)
  have ab : A ⊆ B := filter_subset _ _
  have bx : B ⊆ X := sdiff_subset
  have xs : X ⊆ C.primes := sdiff_subset
  have xgt (x : ℕ) (hx : x ∈ B) : (1:ℚ) < x := by
    exact_mod_cast (C.elementary x (xs (bx hx))).1.one_lt
  have hcard : (A.card:ℚ) ≤ (roots P).card := by exact_mod_cast C.charged_card P hp
  have a_sum : ∑ x ∈ A, loss x ≤ 2*((roots P).card:ℚ)/M := by
    calc
      _ ≤ ∑ _x ∈ A, 2/M := sum_le_sum fun x hx =>
        Phantom167772161.ordinary_loss hm (above x (bx (ab hx)))
      _ = (A.card:ℚ)*(2/M) := by simp
      _ ≤ (roots P).card*(2/M) := mul_le_mul_of_nonneg_right hcard (div_nonneg (by decide) hm.le)
      _ = _ := by ring
  have bound : ∑ x ∈ B, loss x ≤ K/M := by
    have hsplit := sum_sdiff (f := loss) ab
    change ∑ x ∈ B \ A, loss x ≤ 12/M at hphantom
    rw [←hsplit]
    calc
      _ ≤ 12/M + 2*((roots P).card:ℚ)/M := add_le_add hphantom a_sum
      _ = _ := by dsimp [K]; ring
  have hu (x : ℕ) (hx : x ∈ B) : 0 ≤ loss x ∧ loss x ≤ 1 := by
    have hx' := xgt x hx
    have hpos : 0 < (x:ℚ)+1 := by linarith
    exact ⟨div_nonneg (by decide) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩
  have lower : 1-K/M ≤ ∏ x ∈ B, (1-loss x) :=
    (sub_le_sub_left bound 1).trans (Phantom167772161.product_losses B loss hu)
  have hsafe : 0 < 1-K/M := sub_pos.mpr ((div_lt_iff₀ hm).mpr (by simpa using hk))
  have convert (x : ℕ) (hx : x ∈ B) : ((x+1:ℚ)/(x-1:ℚ)) = (1-loss x)⁻¹ := by
    have hx' := xgt x hx
    have h1 : (x:ℚ)-1 ≠ 0 := by linarith
    have h2 : (x:ℚ)+1 ≠ 0 := by linarith
    dsimp only [loss]
    have eqn : 1-(2:ℚ)/((x:ℚ)+1) = ((x:ℚ)-1)/((x:ℚ)+1) := by
      field_simp
      <;> ring
    rw [eqn, inv_div]
  calc
    _ ≤ ∏ x ∈ B, ((x+1:ℚ)/(x-1:ℚ)) := C.remainder_product X xs
    _ = (∏ x ∈ B, (1-loss x))⁻¹ := by rw [prod_congr rfl convert, prod_inv_distrib]
    _ ≤ (1-K/M)⁻¹ := inv_anti₀ hsafe lower
    _ = M/(M-K) := by
      have eqn : 1-K/M = (M-K)/M := by rw [sub_div,div_self hm.ne']
      rw [eqn,inv_div]

/-- Uniform bound for every continuation of the current prime prefix. -/
theorem remainder_bound (C : OMA.W95.SimplePart 167772161) (P : Finset ℕ)
    (hp : P ⊆ C.primes) (M : ℚ) (hm : 0 < M) (hz : 2*M ≤ (167772161:ℚ)^2)
    (above : ∀x ∈ C.primes \ P, M < (x:ℚ)) (hk : 2*((roots P).card:ℚ)+12 < M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+12)) := by
  apply C.remainder_of_phantom_bound P hp M hm above hk
  let X := C.primes \ P
  let F := bottoms 167772161 X \ charged 167772161 X
  have fx : F ⊆ X := fun x h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have shape (x : ℕ) (hx : x ∈ F) := C.phantom_shape (by decide) (X := X)
    (show X ⊆ C.primes from sdiff_subset) hx
  apply Phantom167772161.phantom_all_weights F
    (fun x => (x+1).factorization 2) (fun x => (x+1).factorization 167772161)
    hm (by norm_num : (2:ℚ) ≤ 167772161) hz
  · intro x hx
    have := above x (fx hx)
    linarith
  · intro x hx
    exact_mod_cast (shape x hx).2
  · exact fun x hx => (shape x hx).1

end OMA.W95.SimplePart

#print axioms OMA.W95.SimplePart.remainder_of_phantom_bound

#print axioms OMA.W95.SimplePart.remainder_bound
