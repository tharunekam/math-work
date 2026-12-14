namespace W32ParallelOffsets
theorem split_label_difference {R : Type*} [CommRing R]
    (c d v a a' : R) :
    (c-d)*(v-a')-(c-d)*(v-a)=(c-d)*(a-a') := by ring

theorem split_secant_product_dvd (P Q u v : ℤ)
    (hu : P ∣ u) (hv : Q ∣ v) : P*Q ∣ u*v := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a*b, ?_⟩
  rw [ha,hb]
  ring

theorem injective_offset_norm_of_chord_bound (P Q chord : ℤ)
    (hp : 0 < P*Q) (hc : 0 ≤ chord) (hlt : chord < P*Q)
    (hd : P*Q ∣ chord) : chord=0 := by
  obtain ⟨k,hk⟩ := hd
  by_contra h
  have hkpos : 0 < k := by
    by_contra hneg
    have hnon : P*Q*k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) (le_of_not_gt hneg)
    omega
  have hge : P*Q ≤ P*Q*k := by
    have h1 : (1:ℤ) ≤ k := by omega
    simpa using mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
  omega
end W32ParallelOffsets

namespace W32ParallelWitness
def A : Finset (ℤ × ℤ) :=
  {(0,0),(-79,-69),(-69,10),(-10,-79),(-20,25),(49,15),(-30,-54),(59,94)}
def B : Finset (ℤ × ℤ) :=
  {(-20,11),(49,1),(-30,-68),(59,80),(-19,-36),(-9,43),(-78,53),(-88,-26)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A ×ˢ B).image (fun ab => sq ab.1 ab.2)
theorem exact_palette : A.card=8 ∧ B.card=8 ∧ labels.card=38 := by decide
theorem exact_activity :
    ((A ×ˢ B).filter (fun ab => sq ab.1 ab.2 % 7=0)).card=36 ∧
    ((A ×ˢ B).filter (fun ab => sq ab.1 ab.2 % 13=0)).card=34 ∧
    ((A ×ˢ B).filter (fun ab => sq ab.1 ab.2 % 61=0)).card=1 := by decide
theorem complete_coverage : ∀ ab ∈ A ×ˢ B,
    sq ab.1 ab.2 % 7=0 ∨ sq ab.1 ab.2 % 13=0 ∨ sq ab.1 ab.2 % 61=0 := by decide
theorem primitive : (196:ℤ) ∈ labels ∧ (247:ℤ) ∈ labels ∧ Nat.gcd 196 247=1 := by decide
end W32ParallelWitness
