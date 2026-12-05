import TernaryWitness
import TernaryUniversal

/-! Exact counting function of the explicit base-four set at powers of four. -/

open Finset
open scoped Classical

namespace Erdos66Certificates.BaseFour

theorem ones_identity (m : ℕ) : 3*ones m+1=4^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [ones, pow_succ]; omega

theorem thin_window (m : ℕ) (a : ℕ) : a ∈ binaryWords m ↔ Thin a ∧ a < 4^m := by
  constructor
  · intro ha
    obtain ⟨hle,hthin,_⟩ := reflect_word m ha
    exact ⟨hthin,by have := ones_identity m; omega⟩
  · rintro ⟨ha,hle⟩
    induction m generalizing a with
    | zero =>
      have he : a=0 := by simpa only [pow_zero, Nat.lt_one_iff] using hle
      subst a
      exact Finset.mem_singleton_self _
    | succ m ih =>
      obtain ⟨hthin,hd⟩ := thin_quarter ha
      have hw := ih (a/4) hthin (by rw [pow_succ] at hle; omega)
      change a ∈ ((binaryWords m).image fun v => 4*v) ∪ ((binaryWords m).image fun v => 4*v+1)
      rcases Nat.eq_zero_or_pos (a%4) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a/4,hw,by change 4*(a/4)=a; omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a/4,hw,by change 4*(a/4)+1=a; omega⟩)

/-- The exact prefix cardinality. Adding m to the count avoids truncated subtraction. -/
theorem size_on_powers (m : ℕ) :
    ((range (4^m)).filter fun n => n ∈ S).card + m = (m+1)*2^m := by
  classical
  let inside (A : Set ℕ) := (range (4^m)).filter fun n => n ∈ A
  have inside_mem (A : Set ℕ) (n : ℕ) : n ∈ inside A ↔ n < 4^m ∧ n ∈ A := by
    simp only [inside, Finset.mem_filter, Finset.mem_range]
  have hU : inside U = binaryWords m := by
    ext n
    rw [inside_mem, thin_window]
    exact and_comm
  let p : ℕ → ℕ := fun j => 4^j
  have pinj : Function.Injective p := by
    intro i j h
    simpa only [p, Nat.log_pow (by decide : 1 < 4)] using congrArg (Nat.log 4) h
  have powers : inside shifts = (range m).image p := by
    ext n
    rw [inside_mem]
    constructor
    · rintro ⟨hlt,j,rfl⟩
      change (4:ℕ)^j < 4^m at hlt
      exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr
        (by by_contra! hh; have := Nat.pow_le_pow_right (by decide : 0 < 4) hh; omega),rfl⟩
    · intro hn
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
      exact ⟨Nat.pow_lt_pow_right (by decide : 1 < 4) (Finset.mem_range.mp hj),j,rfl⟩
  let pair (z : ℕ × ℕ) := 2*z.1+4^z.2
  let domain := (binaryWords m).product (range m)
  have shifted : inside (pairSums V shifts) = domain.image pair := by
    ext n
    rw [inside_mem]
    constructor
    · rintro ⟨hlt,_,⟨a,ha,rfl⟩,_,⟨j,rfl⟩,he⟩
      change 2*a+4^j=n at he
      have hp₀ : 0 ≤ (4:ℕ)^j := Nat.zero_le _
      have hj : j<m := by
        by_contra! hh
        have := Nat.pow_le_pow_right (by decide : 0 < 4) hh
        omega
      exact Finset.mem_image.mpr ⟨(a,j),Finset.mem_product.mpr
        ⟨(thin_window m a).mpr ⟨ha,by omega⟩,Finset.mem_range.mpr hj⟩,he⟩
    · intro hn
      obtain ⟨⟨a,j⟩,hz,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨ha,hj⟩ := Finset.mem_product.mp hz
      obtain ⟨hbound,hthin,_⟩ := reflect_word m ha
      have hpow : 4*(4:ℕ)^j ≤ 4^m := by
        have h := Nat.pow_le_pow_right (by decide : 0 < 4)
          (show j+1 ≤ m from Finset.mem_range.mp hj)
        rw [pow_succ] at h
        omega
      have hid := ones_identity m
      exact ⟨by change 2*a+4^j<4^m; omega,2*a,⟨a,hthin,rfl⟩,4^j,⟨j,rfl⟩,rfl⟩
  have injective : Set.InjOn pair (↑domain : Set (ℕ × ℕ)) := by
    rintro ⟨a,i⟩ hai ⟨b,j⟩ hbj he
    obtain ⟨ha,_⟩ := Finset.mem_product.mp hai
    obtain ⟨hb,_⟩ := Finset.mem_product.mp hbj
    have hu := ((thin_window m a).mp ha).1
    have hv := ((thin_window m b).mp hb).1
    have h := direct_shifts (show 2*a ∈ V from ⟨a,hu,rfl⟩) (show 4^i ∈ shifts from ⟨i,rfl⟩)
      (show 2*b ∈ V from ⟨b,hv,rfl⟩) (show 4^j ∈ shifts from ⟨j,rfl⟩) he
    have hd : 2*a=2*b := h.1
    exact Prod.ext (by change a=b; omega) (pinj h.2)
  have hunion : inside U ∪ inside (pairSums V shifts) = inside S := by
    ext n
    simp only [Finset.mem_union,inside_mem,S,Set.mem_union]
    tauto
  have hinter' : inside U ∩ inside (pairSums V shifts) = inside (U ∩ pairSums V shifts) := by
    ext n
    simp only [Finset.mem_inter,inside_mem,Set.mem_inter_iff]
    tauto
  have hinter := hinter'.trans (congrArg inside intersection_eq_shifts)
  have h := Finset.card_union_add_card_inter (inside U) (inside (pairSums V shifts))
  rw [hunion,hinter,powers,Finset.card_image_of_injective _ pinj,Finset.card_range,
    shifted, Finset.card_image_of_injOn injective, hU] at h
  have hdomain : domain.card = (binaryWords m).card*(range m).card := Finset.card_product _ _
  calc
    _ = 2^m+2^m*m := by simpa only [hdomain,binary_card,Finset.card_range] using h
    _ = _ := by ring

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.thin_window
#print axioms Erdos66Certificates.BaseFour.size_on_powers
