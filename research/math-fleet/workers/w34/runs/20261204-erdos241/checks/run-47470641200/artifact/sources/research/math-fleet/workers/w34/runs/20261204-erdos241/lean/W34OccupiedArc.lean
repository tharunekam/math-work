import W34SignedSupport

/-! # A concentrated phase arc supplies a dense set of integer signed values -/

namespace W34OccupiedArc

open W34Signed W34SignedSupport

def inArc (θ β δ : ℝ) (t : ℤ) : Prop :=
  ∃ z : ℤ, |(t:ℝ)*θ - β - (z:ℝ)| ≤ δ

theorem signed_arc {D : Finset ℕ} {θ β δ : ℝ}
    (hD : ∀ d ∈ D, inArc θ β δ d) {t : ℤ} (ht : t ∈ fullSignedImage D) :
    inArc θ β (3*δ) t := by
  obtain ⟨⟨⟨a,b⟩,c⟩,habc,hval⟩ := Finset.mem_image.mp ht
  obtain ⟨hab,hc⟩ := Finset.mem_product.mp habc
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  obtain ⟨za,hza⟩ := hD a ha
  obtain ⟨zb,hzb⟩ := hD b hb
  obtain ⟨zc,hzc⟩ := hD c hc
  change (a:ℤ)+(b:ℤ)-(c:ℤ) = t at hval
  refine ⟨za+zb-zc,?_⟩
  rw [← hval]
  push_cast at hza hzb hzc ⊢
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp hza
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hzb
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hzc
  exact abs_le.mpr ⟨by linarith only [ha₁,hb₁,hc₂],by linarith only [ha₂,hb₂,hc₁]⟩

theorem signed_card_quarter {D : Finset ℕ} (hb : IsB3 D) :
    D.card^3 ≤ 4*(fullSignedImage D).card := by
  rw [card_fullSignedImage hb]
  by_cases h : D.card ≤ 1
  · by_cases h0 : D.card = 0
    · simp [h0]
    · have h1 : D.card = 1 := by omega
      simp [h1]
  have hlin : D.card ≤ 2*(D.card-1) := by omega
  have hmul := Nat.mul_le_mul_left (D.card^2) hlin
  have hhalf : D.card^2*(D.card-1) ≤ 2*(D.card^2*(D.card-1)/2)+1 := by omega
  rw [pow_succ]
  calc
    D.card^2*D.card ≤ D.card^2*(2*(D.card-1)) := hmul
    _ = 2*(D.card^2*(D.card-1)) := by ring
    _ ≤ _ := by omega

theorem signed_arc_witness {D : Finset ℕ} {N : ℕ} (hb : IsB3 D)
    (hN : D ⊆ Finset.Icc 1 N) {θ β δ : ℝ} (hD : ∀ d ∈ D, inArc θ β δ d) :
    ∃ T : Finset ℤ, D.card^3 ≤ 4*T.card ∧
      T ⊆ Finset.Icc ((2:ℤ)-N) (2*(N:ℤ)-1) ∧ ∀ t ∈ T, inArc θ β (3*δ) t :=
  ⟨fullSignedImage D, signed_card_quarter hb, fullSignedImage_subset_interval hN,
    fun _ ht => signed_arc hD ht⟩

theorem small_gap {T : Finset ℕ} {n k : ℕ} (hs : T ⊆ Finset.range n)
    (hk : 0 < k) (hc : n/k+1 < T.card) :
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ y-x < k := by
  classical
  have hh : T.image (fun t => t/k) ⊆ Finset.range (n/k+1) := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
    have htn := (Finset.mem_range.mp (hs ht)).le
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htn))
  have hcap := Finset.card_le_card hh
  rw [Finset.card_range] at hcap
  by_contra hno
  have hinj : Set.InjOn (fun t : ℕ => t/k) (↑T) := by
    intro x hx y hy hxy
    change x/k = y/k at hxy
    have hxm := Nat.mod_add_div x k
    have hym := Nat.mod_add_div y k
    rw [hxy] at hxm
    have hxr := Nat.mod_lt x hk
    have hyr := Nat.mod_lt y hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno ⟨x,hx,y,hy,hlt,by omega⟩
    · exact hno ⟨y,hy,x,hx,hgt,by omega⟩
  rw [Finset.card_image_of_injOn hinj] at hcap
  omega

theorem rational_drift {α N ζ k δ : ℝ} (hα : 0 < α) (hζ : 0 < ζ) (hk : 0 < k)
    (hd : 36*N*δ ≤ α*N/4) (hshort : 2*k ≤ α*N/4)
    (hcount : α*N ≤ 36*N*δ + 12*k*δ/ζ + 2*k) :
    N*ζ/k ≤ 24*δ/α := by
  have h : α*N/2 ≤ 12*k*δ/ζ := by linarith only [hd,hshort,hcount]
  have h' := (le_div_iff₀ hζ).mp h
  apply (le_div_iff₀ hα).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hk).mpr
  nlinarith only [h']

end W34OccupiedArc
