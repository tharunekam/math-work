import Mathlib
namespace W13Q3FreePrime
-- Uncompiled research draft. Finite cores and paired-divisor bridge only.
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega


abbrev ShiftPass (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2

theorem reject_known_factor {n j d : ℕ} (hpass : ShiftPass n)
    (hj : 0 < j) (hsize : d*d + j < n) (hd : d ∣ n-j)
    (hbad : j+2 < 2*d.divisors.card) : False := by
  have hlow := divisor_pair_lower hd (show d*d < n-j by omega)
  have hhigh := hpass j hj (by omega)
  omega

theorem mod17_witnesses : ∀ a : Fin 17,
    a.val ∉ ([0,11,13,14,15] : List ℕ) →
    ∃ j : Fin 25, 0 < j.val ∧ j.val % 17 = a.val ∧
      j.val ∣ 1441440 ∧ j.val.Coprime 17 ∧
      j.val + 2 < 2*(17*j.val).divisors.card ∧
      (17*j.val)^2 + j.val ≤ 200000 := by decide

theorem mod17_necessary {n : ℕ} (hw : 1441440 ∣ n)
    (hlarge : 200000 < n) (hpass : ShiftPass n) :
    n % 17 ∈ ([0,11,13,14,15] : List ℕ) := by
  by_contra hbad
  obtain ⟨j,hj,hres,hd,hcop,hm,hs⟩ :=
    mod17_witnesses ⟨n%17,Nat.mod_lt _ (by decide)⟩ hbad
  have h17 : n ≡ j.val [MOD 17] := hres.symm
  have hdiv : j.val*17 ∣ n-j.val :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub (hd.trans hw) (dvd_refl _)) h17.symm.dvd'
  apply reject_known_factor hpass hj (d:=17*j.val)
  · rw [← pow_two]; omega
  · simpa [Nat.mul_comm] using hdiv
  · exact hm

theorem q_layer_one : ∀ q a : Fin 17,
    q.val ∈ ([3,12,16] : List ℕ) → a.val ≠ 0 →
    (q.val+2*a.val^4+15)%17 ∉ ([0,11,13,14,15] : List ℕ) := by decide

theorem q3_layer_nine : ∀ a b : Fin 17, a.val ≠ 0 → b.val ≠ 0 →
    (3*((10*a.val*b.val)^8%17)+2*(a.val^4%17)+15)%17 ∈
      ([0,11,13,14,15] : List ℕ) →
    a.val^4%17=1 ∧ b.val^8%17=1 ∧
      (10*a.val*b.val)^8%17=16 ∧
      (3*((10*a.val*b.val)^8%17)+2*(a.val^4%17)+15)%17=14 := by decide

theorem q3_layer_five : ∀ a b : Fin 17, a.val ≠ 0 → b.val ≠ 0 →
    (3*((10*a.val*b.val)^4%17)+2*(a.val^4%17)+15)%17 ∈
      ([0,11,13,14,15] : List ℕ) →
    b.val ∈ ([6,7,10,11] : List ℕ) := by decide

#print axioms mod17_witnesses
#print axioms mod17_necessary
#print axioms q_layer_one
#print axioms q3_layer_nine
#print axioms q3_layer_five
end W13Q3FreePrime
