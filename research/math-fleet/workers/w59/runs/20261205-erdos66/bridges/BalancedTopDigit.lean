import UBaseFourMass

/-! Three of the four pairs of leading binary digits give a doubled sum below
the next power of four. The finite words here are the original base-four words. -/

open Finset

namespace Erdos66Certificates.BaseFour

theorem doubled_pair_count (m : ℕ) :
    (((binaryWords (m+1)).product (binaryWords (m+1))).filter
      fun z => 2*z.1 + 2*z.2 < 4^(m+1)).card = 3*4^m := by
  let W := binaryWords (m+1)
  let L := binaryWords m
  let high := W \ L
  have sub : L ⊆ W := by
    intro x hx
    obtain ⟨ht,hl⟩ := (thin_window m x).mp hx
    apply (thin_window (m+1) x).mpr
    refine ⟨ht,?_⟩
    rw [pow_succ]
    omega
  have high_iff (x : ℕ) (hx : x ∈ W) : x ∈ high ↔ 4^m ≤ x := by
    have ht := ((thin_window (m+1) x).mp hx).1
    constructor
    · intro hh
      by_contra! small
      exact (Finset.mem_sdiff.mp hh).2 ((thin_window m x).mpr ⟨ht,small⟩)
    · intro large
      exact Finset.mem_sdiff.mpr ⟨hx,fun hl => (not_lt_of_ge large) ((thin_window m x).mp hl).2⟩
  have one_low {a b : ℕ} (ha : a ∈ W) (hb : b ∈ W) (low : a < 4^m) :
      2*a + 2*b < 4^(m+1) := by
    have haL := (thin_window m a).mpr ⟨((thin_window (m+1) a).mp ha).1,low⟩
    have h₁ := (reflect_word m haL).1
    have h₂ := (reflect_word (m+1) hb).1
    have h₃ := ones_identity m
    have h₄ := ones_identity (m+1)
    rw [pow_succ] at h₄ ⊢
    omega
  have good : ((W.product W).filter fun z => 2*z.1+2*z.2 < 4^(m+1)) =
      W.product W \ high.product high := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨hw,hlt⟩ := Finset.mem_filter.mp h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hw
      refine Finset.mem_sdiff.mpr ⟨hw,fun hh => ?_⟩
      obtain ⟨hah,hbh⟩ := Finset.mem_product.mp hh
      have h₁ := (high_iff a ha).mp hah
      have h₂ := (high_iff b hb).mp hbh
      change 2*a+2*b < 4^(m+1) at hlt
      rw [pow_succ] at hlt
      omega
    · intro h
      obtain ⟨hw,hnot⟩ := Finset.mem_sdiff.mp h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hw
      refine Finset.mem_filter.mpr ⟨hw,?_⟩
      change 2*a+2*b < 4^(m+1)
      by_cases hlow : a < 4^m
      · exact one_low ha hb hlow
      · have lowb : b < 4^m := by
          by_contra! highb
          exact hnot (Finset.mem_product.mpr
            ⟨(high_iff a ha).mpr (by omega), (high_iff b hb).mpr highb⟩)
        have := one_low hb ha lowb
        omega
  have hc := Finset.card_sdiff_add_card_eq_card sub
  change high.card + (binaryWords m).card = (binaryWords (m+1)).card at hc
  simp only [binary_card, pow_succ] at hc
  have high_card : high.card = 2^m := by omega
  have ww_card : W.card = 2^(m+1) := binary_card (m+1)
  have hhsub : high.product high ⊆ W.product W := by
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
    exact Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp hb).1⟩
  have hcount := Finset.card_sdiff_add_card_eq_card hhsub
  rw [← good] at hcount
  have hsquare (k : ℕ) : (2:ℕ)^k * 2^k = 4^k := (mul_pow 2 2 k).symm
  simp only [Finset.card_product, high_card, ww_card, hsquare] at hcount
  have step : (4 : ℕ)^(m+1) = 4^m*4 := pow_succ _ _
  change ((W.product W).filter fun z => 2*z.1+2*z.2 < 4^(m+1)).card = 3*4^m
  omega

end Erdos66Certificates.BaseFour

#print axioms Erdos66Certificates.BaseFour.doubled_pair_count
