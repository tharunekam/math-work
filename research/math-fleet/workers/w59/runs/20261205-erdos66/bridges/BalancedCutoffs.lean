import BalancedTopDigit

/-! Exact pair counts for two thin words at one, two, and three quarters of
the next power of four. The words are the original digit finsets. -/

open Finset

namespace Erdos66Certificates.BaseFour

private theorem words_step_subset (m : ℕ) : binaryWords m ⊆ binaryWords (m+1) := by
  intro x hx
  obtain ⟨ht,hl⟩ := (thin_window m x).mp hx
  apply (thin_window (m+1) x).mpr
  refine ⟨ht,?_⟩
  rw [pow_succ]
  omega

/-- A sum below one leading place has two zero leading digits. -/
theorem thin_pair_count_one (m : ℕ) :
    (((binaryWords (m+1)).product (binaryWords (m+1))).filter
      fun z => z.1 + z.2 < 4^m).card = 4^m := by
  let W := binaryWords (m+1)
  let L := binaryWords m
  have good : ((W.product W).filter fun z => z.1+z.2 < 4^m) = L.product L := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨hw,small⟩ := Finset.mem_filter.mp h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hw
      change a+b < 4^m at small
      exact Finset.mem_product.mpr
        ⟨(thin_window m a).mpr ⟨((thin_window (m+1) a).mp ha).1,by omega⟩,
         (thin_window m b).mpr ⟨((thin_window (m+1) b).mp hb).1,by omega⟩⟩
    · intro h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨words_step_subset m ha,words_step_subset m hb⟩,?_⟩
      have h₁ := (reflect_word m ha).1
      have h₂ := (reflect_word m hb).1
      have h₃ := ones_identity m
      change a+b < 4^m
      omega
  change ((W.product W).filter fun z => z.1+z.2 < 4^m).card = 4^m
  rw [good, Finset.card_product]
  change (binaryWords m).card * (binaryWords m).card = 4^m
  simp only [binary_card]
  exact (mul_pow 2 2 m).symm

/-- A sum below twice the leading place excludes only two leading ones. -/
theorem thin_pair_count_two (m : ℕ) :
    (((binaryWords (m+1)).product (binaryWords (m+1))).filter
      fun z => z.1 + z.2 < 2*4^m).card = 3*4^m := by
  have good : (((binaryWords (m+1)).product (binaryWords (m+1))).filter
      fun z => z.1+z.2 < 2*4^m) =
      (((binaryWords (m+1)).product (binaryWords (m+1))).filter
      fun z => 2*z.1+2*z.2 < 4^(m+1)) := by
    apply Finset.filter_congr
    intro z _
    rw [pow_succ]
    omega
  rw [good]
  exact doubled_pair_count m

/-- Every sum of two words is below three leading places. -/
theorem thin_pair_count_three (m : ℕ) :
    (((binaryWords (m+1)).product (binaryWords (m+1))).filter
      fun z => z.1 + z.2 < 3*4^m).card = 4^(m+1) := by
  have good : (((binaryWords (m+1)).product (binaryWords (m+1))).filter
      fun z => z.1+z.2 < 3*4^m) = (binaryWords (m+1)).product (binaryWords (m+1)) := by
    apply Finset.filter_eq_self.mpr
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
    have h₁ := (reflect_word (m+1) ha).1
    have h₂ := (reflect_word (m+1) hb).1
    have hid := ones_identity (m+1)
    rw [pow_succ] at hid
    omega
  rw [good, Finset.card_product]
  simp only [binary_card]
  exact (mul_pow 2 2 (m+1)).symm

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.thin_pair_count_one
#print axioms Erdos66Certificates.BaseFour.thin_pair_count_two
#print axioms Erdos66Certificates.BaseFour.thin_pair_count_three
