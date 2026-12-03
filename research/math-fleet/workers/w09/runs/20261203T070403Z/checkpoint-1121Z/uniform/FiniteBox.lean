import HyperBox

/-! Interval transfer for the exact small-dimension signed-grid certificates. -/

namespace MO121687.TopBox
open MO121687.TopOrder
open Finset

theorem choose_cross {a b : ℕ} (hab : a ≤ b) (i : ℕ) :
    a.choose (i+1)*b.choose i ≤ a.choose i*b.choose (i+1) := by
  apply Nat.le_of_mul_le_mul_right (c := i+1) _ (by omega)
  calc
    _ = (a.choose (i+1)*(i+1))*b.choose i := by ring
    _ = a.choose i*(a-i)*b.choose i := by rw [Nat.choose_succ_right_eq]
    _ ≤ a.choose i*(b-i)*b.choose i := by gcongr
    _ = a.choose i*(b.choose (i+1)*(i+1)) := by rw [Nat.choose_succ_right_eq]; ring
    _ = _ := by ring

theorem choose_ratio_up {a b g : ℕ} (hab : a ≤ b) (hga : g ≤ a) :
    MonotoneOn (fun i => (b.choose i : ℚ)/(a.choose i : ℚ)) (↑(range (g+1)) : Set ℕ) := by
  have he : (↑(range (g+1)) : Set ℕ) = Set.Icc 0 g := by ext i; simp [Nat.lt_succ_iff]
  rw [he]
  apply monotoneOn_ratio_Icc
  · intro i hi
    exact_mod_cast Nat.choose_pos (hi.2.trans hga)
  · intro i _ _
    have h := choose_cross hab i
    exact_mod_cast (by simpa only [mul_comm] using h :
      b.choose i*a.choose (i+1) ≤ b.choose (i+1)*a.choose i)

theorem choose_ratio_down {a b : ℕ} (hab : a ≤ b) :
    Antitone (fun i => (a.choose i : ℚ)/(b.choose i : ℚ)) := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases hi : i+1 ≤ b
  · apply (div_le_div_iff₀ _ _).mpr
    · exact_mod_cast choose_cross hab i
    · exact_mod_cast Nat.choose_pos hi
    · exact_mod_cast Nat.choose_pos (by omega : i ≤ b)
  · simp only [Nat.choose_eq_zero_of_lt (by omega : b < i+1),Nat.cast_zero,div_zero]
    positivity

/-- Taking U from the lower and V from the upper dimension endpoint transports
one signed reference through a whole integer dimension interval. Factor out
the common binomial coefficients so that truncated supports cause no division
by a weight that should contribute. -/
theorem upperMass_interval {lo hi n k b g : ℕ} {D : ℕ × ℕ → ℚ}
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hk : k ≤ lo) (hb : b ≤ n)
    (hfull : lo = hi ∨ g ≤ lo-k)
    (href : UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
      (hyp lo (lo-k) g z.1 : ℚ)*(hyp hi b g z.2 : ℚ)*D z)) :
    UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
      (hyp n (n-k) g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*D z) := by
  rcases hfull with he | hfull
  · have he' : n=lo := by omega
    subst n; subst hi; exact href
  let U := fun i => ((n-k).choose i : ℚ)/((lo-k).choose i : ℚ)
  let V := fun j => ((n-b).choose (g-j) : ℚ)/((hi-b).choose (g-j) : ℚ)
  let r := fun z : ℕ×ℕ => U z.1*V z.2
  have hu : ∀ i, 0 ≤ U i := by intro i; dsimp [U]; positivity
  have hv : ∀ j, 0 ≤ V j := by intro j; dsimp [V]; positivity
  have hmU := choose_ratio_up (a:=lo-k) (b:=n-k) (Nat.sub_le_sub_right hlo k) hfull
  have hmV := choose_ratio_down (Nat.sub_le_sub_right hhi b)
  have hm : MonotoneOn r (↑(range (g+1) ×ˢ range (g+1)) : Set (ℕ×ℕ)) := by
    intro z hz y hy h
    exact mul_le_mul (hmU (mem_product.mp hz).1 (mem_product.mp hy).1 h.1)
      (hmV (Nat.sub_le_sub_left h.2 g)) (hv _) (hu _)
  have h := upperMass_mul href (r:=r) (fun z _ => mul_nonneg (hu _) (hv _)) hm
  intro t hts ht
  refine (h t hts ht).trans_eq (sum_congr rfl ?_)
  intro z hz
  obtain ⟨hiu,hiv⟩ := mem_product.mp (hts hz)
  have hu' := (mem_range_succ_iff.mp hiu).trans hfull
  have hzU : ((lo-k).choose z.1 : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hu').ne'
  change U z.1*V z.2*((hyp lo (lo-k) g z.1 : ℚ)*(hyp hi b g z.2 : ℚ)*D z) = _
  dsimp [U,V,hyp]
  rw [show lo-(lo-k)=k by omega,show n-(n-k)=k by omega]
  simp only [Nat.cast_mul]
  by_cases hpos : g-z.2 ≤ hi-b
  · have hzV : ((hi-b).choose (g-z.2) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hpos).ne'
    field_simp [hzU,hzV]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hpos),
      Nat.choose_eq_zero_of_lt (by omega : n-b < g-z.2)]

theorem interval_raw_of_check {lo hi n k b g d : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hk : k ≤ lo) (hb : b ≤ n) (hfull : lo = hi ∨ g ≤ lo-k)
    (hd : 2 ≤ d) (hdeg : d ≤ 3*g)
    (h : checkRef g (hypWeights lo (lo-k) g) (hypWeights hi b g) = true) :
    UpperMass (range (g+1) ×ˢ range (g+1)) (fun z =>
      (hyp n (n-k) g z.1 : ℚ)*(hyp n b g z.2 : ℚ)*(gap g d z.1 z.2 : ℚ)) := by
  apply upperMass_interval hlo hhi hk hb hfull
  intro t hts ht
  have h0 := upperMass_of_checkRef hd hdeg h t hts ht
  refine h0.trans_eq (sum_congr rfl ?_)
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp (hts hz)
  rw [mem_range_succ_iff] at hx hy
  simp only [signedGap,Int.cast_mul,Int.cast_natCast,weight_hypWeights hx,weight_hypWeights hy]

end MO121687.TopBox
