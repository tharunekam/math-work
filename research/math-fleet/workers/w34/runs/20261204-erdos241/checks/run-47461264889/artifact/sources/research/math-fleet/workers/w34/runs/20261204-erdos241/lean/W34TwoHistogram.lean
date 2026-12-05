import W34HallCharacters

/-!
# The histogram of a character whose nonprincipal powers have zero amplitude

A finite geometric sum avoids choosing a primitive root or an enumeration of
the cyclic image. The annihilator may be a multiple of the character order.
-/

open scoped BigOperators

namespace W34TwoHistogram

open W34GroupFourier

theorem geom_average {z : ℂ} {n : ℕ} (hz : z^n=1) :
    (∑ k ∈ Finset.range n, z^k) = if z=1 then (n:ℂ) else 0 := by
  by_cases h : z=1
  · simp [h]
  · rw [if_neg h]
    have he := geom_sum_mul z n
    rw [hz,sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)

noncomputable section

open Classical

variable {G : Type*} [AddCommGroup G]

theorem char_difference_one (ψ : AddChar G ℂ) (a b : G) :
    ψ (a-b)=1 ↔ ψ a=ψ b := by
  constructor
  · intro h
    calc
      ψ a = ψ ((a-b)+b) := by rw [sub_add_cancel]
      _ = ψ (a-b)*ψ b := ψ.map_add_eq_mul _ _
      _ = ψ b := by rw [h,one_mul]
  · intro h
    calc
      ψ (a-b) = ψ a*ψ (-b) := by rw [sub_eq_add_neg,ψ.map_add_eq_mul]
      _ = ψ b*ψ (-b) := by rw [h]
      _ = 1 := by rw [← ψ.map_add_eq_mul,add_neg_cancel,ψ.map_zero_eq_one]

theorem value_histogram (A : Finset G) (ψ : AddChar G ℂ) (n : ℕ)
    (hn : n • ψ=0) (hvan : ∀ k < n, k • ψ ≠ 0 → amplitude A (k • ψ)=0)
    (b : G) :
    n*(A.filter (fun a => ψ a=ψ b)).card =
      A.card*((Finset.range n).filter (fun k => k • ψ=0)).card := by
  classical
  have hgeom (a : G) : (∑ k ∈ Finset.range n, (ψ (a-b))^k) =
      if ψ a=ψ b then (n:ℂ) else 0 := by
    have hpow : (ψ (a-b))^n=1 := by
      rw [← AddChar.nsmul_apply,hn,AddChar.zero_apply]
    rw [geom_average hpow]
    by_cases h : ψ a=ψ b
    · rw [if_pos ((char_difference_one ψ a b).mpr h), if_pos h]
    · rw [if_neg (fun he => h ((char_difference_one ψ a b).mp he)), if_neg h]
  have hcoeff (k : ℕ) (hk : k ∈ Finset.range n) :
      (∑ a ∈ A, (ψ (a-b))^k) = if k • ψ=0 then (A.card:ℂ) else 0 := by
    calc
      _ = amplitude A (k • ψ) * (k • ψ) (-b) := by
        simp only [amplitude,Finset.sum_mul,AddChar.nsmul_apply,sub_eq_add_neg,
          AddChar.map_add_eq_mul,mul_pow]
      _ = _ := by
        by_cases h : k • ψ=0
        · rw [if_pos h,h,amplitude_zero,AddChar.zero_apply,mul_one]
        · rw [if_neg h,hvan k (Finset.mem_range.mp hk) h,zero_mul]
  have hc : (n:ℂ)*((A.filter (fun a => ψ a=ψ b)).card:ℂ) =
      (A.card:ℂ)*(((Finset.range n).filter (fun k => k • ψ=0)).card:ℂ) := by
    calc
      _ = ∑ a ∈ A, if ψ a=ψ b then (n:ℂ) else 0 := by
        rw [← Finset.sum_filter]
        simp [mul_comm]
      _ = ∑ a ∈ A, ∑ k ∈ Finset.range n, (ψ (a-b))^k := by simp only [hgeom]
      _ = ∑ k ∈ Finset.range n, ∑ a ∈ A, (ψ (a-b))^k := Finset.sum_comm
      _ = ∑ k ∈ Finset.range n, if k • ψ=0 then (A.card:ℂ) else 0 :=
        Finset.sum_congr rfl hcoeff
      _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]
  exact_mod_cast hc

theorem even_value_fibers (A : Finset G) (ψ : AddChar G ℂ) {n : ℕ} (hn : 0<n)
    (hann : n • ψ=0) (hvan : ∀ k < n, k • ψ ≠ 0 → amplitude A (k • ψ)=0)
    (hd : 2*n ∣ A.card) (b : G) : 2 ∣ (A.filter (fun a => ψ a=ψ b)).card := by
  obtain ⟨q,hq⟩ := hd
  let z := ((Finset.range n).filter (fun k => k • ψ=0)).card
  refine ⟨q*z, Nat.eq_of_mul_eq_mul_left hn ?_⟩
  calc
    _ = A.card*z := value_histogram A ψ n hann hvan b
    _ = n*(2*(q*z)) := by rw [hq]; ring

end

end W34TwoHistogram
