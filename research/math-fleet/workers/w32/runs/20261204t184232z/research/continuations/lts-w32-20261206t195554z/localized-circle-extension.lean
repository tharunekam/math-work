import Mathlib

namespace Fleet661

theorem localized_circle_det_identity (x y u v s t : ℤ)
    (hu : 2*(x*u+y*v) = -(u^2+v^2))
    (hv : 2*(x*s+y*t) = -(s^2+t^2)) :
    4*(x^2+y^2)*(u*t-v*s)^2 =
      (u^2+v^2)*(s^2+t^2)*((u-s)^2+(v-t)^2) := by
  calc
    _ = (2*(x*u+y*v))^2*(s^2+t^2) +
        (2*(x*s+y*t))^2*(u^2+v^2) -
        2*(2*(x*u+y*v))*(2*(x*s+y*t))*(u*s+v*t) := by ring
    _ = _ := by rw [hu, hv]; ring

theorem localized_slot_det_dvd (p r u v s t : ℤ)
    (hu : p ∣ u+r*v) (hv : p ∣ s+r*t) : p ∣ u*t-v*s := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a*t-v*b, ?_⟩
  linear_combination t*ha-v*hb

theorem localized_square_minus_even (x : ℤ) : 2 ∣ x^2-x := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x = 2*k ∨ x = 2*k+1 :=
    ⟨x/2, by omega⟩
  rcases hk with h | h
  · rw [h]
    exact ⟨2*k^2-k, by ring⟩
  · rw [h]
    exact ⟨2*k^2+k, by ring⟩

theorem localized_equal_norm_parity (x y u v : ℤ)
    (h : x^2+y^2 = u^2+v^2) : 2 ∣ x+y-(u+v) := by
  obtain ⟨a, ha⟩ := localized_square_minus_even x
  obtain ⟨b, hb⟩ := localized_square_minus_even y
  obtain ⟨c, hc⟩ := localized_square_minus_even u
  obtain ⟨d, hd⟩ := localized_square_minus_even v
  refine ⟨c+d-a-b, ?_⟩
  linear_combination h-ha-hb+hc+hd

theorem localized_even_det (u v s t : ℤ)
    (hu : 2 ∣ u+v) (hv : 2 ∣ s+t) : 2 ∣ u*t-v*s := by
  exact localized_slot_det_dvd 2 1 u v s t (by simpa using hu) (by simpa using hv)

theorem localized_det_threshold (N p D U V W : ℤ)
    (hN : 0 ≤ N) (hd : p ∣ D) (h : 4*N*D^2 = U*V*W)
    (hstrict : U*V*W < 4*N*p^2) : D = 0 := by
  obtain ⟨k, hk⟩ := hd
  by_contra hn
  have hk0 : k ≠ 0 := by
    intro hz
    apply hn
    simp [hk, hz]
  have hk1 : 1 ≤ k^2 := by
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have : k ≤ -1 := by omega
      nlinarith [sq_nonneg (k+1)]
    · have : 1 ≤ k := by omega
      nlinarith [sq_nonneg (k-1)]
  have hm : 0 ≤ 4*N*p^2 := by positivity
  have hle := mul_le_mul_of_nonneg_left hk1 hm
  have hle' : 4*N*p^2 ≤ U*V*W := calc
    _ ≤ (4*N*p^2)*k^2 := by simpa using hle
    _ = _ := by rw [← h, hk]; ring
  exact (not_le_of_gt hstrict) hle'

def localizedSixA : Finset (ℤ × ℤ) :=
  {(424,-425),(425,-424),(426,-423),(425,-426),(426,-425),(427,-424)}

def localizedSixB : Finset (ℤ × ℤ) :=
  {(0,0),(1,1),(1,-1),(2,0),(2,-2),(3,-1)}

def localizedSixSq (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  (p.1.1-p.2.1)^2+(p.1.2-p.2.2)^2

def localizedSixPalette : Finset ℤ :=
  {357013,357017,358705,358709,360401,360405,362101,362105}

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem localizedSix_certificate :
    localizedSixA.card = 6 ∧ localizedSixB.card = 6 ∧
    Disjoint localizedSixA localizedSixB ∧
    (localizedSixA.product localizedSixB).image localizedSixSq =
      localizedSixPalette ∧ localizedSixPalette.card = 8 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem localizedSix_divisors :
    localizedSixPalette.filter
      (fun d => (5 ∣ d ∨ 13 ∣ d ∨ 17 ∣ d ∨ 37 ∣ d ∨ 73 ∣ d ∨ 97 ∣ d) ∧
        (673 ∣ d ∨ 3733 ∣ d ∨ 4937 ∣ d ∨ 8009 ∣ d ∨ 9649 ∣ d ∨
         21001 ∣ d ∨ 71741 ∣ d ∨ 72421 ∣ d)) =
      localizedSixPalette ∧ Nat.gcd 357013 357017 = 1 := by
  decide

end Fleet661
