import Mathlib
namespace W13Q3Q5DegreeFour

-- Finite modular cores and arithmetic bridge; full ordinary proof in README.
-- Uncompiled research draft, no root declaration.
set_option maxRecDepth 4096

theorem cube_mod7 : ∀ a : Fin 7, a.val ≠ 0 →
    a.val^3 % 7 ≠ 2 ∧ a.val^3 % 7 ≠ 3 := by decide

theorem cube_mod13 : ∀ a : Fin 13, a.val ≠ 0 →
    a.val^3 % 13 ≠ 6 := by decide

theorem q5_fourth_mod13 : ∀ a b : Fin 13, a.val ≠ 0 →
    (5*b.val^2 + 2*a.val^4) % 13 = 2 → b.val = 0 := by decide

theorem q3_fourth_mod5 : ∀ a b : Fin 5, a.val ≠ 0 →
    (3*b.val^2 + 2*a.val^4) % 5 = 2 → b.val = 0 := by decide

theorem q5_mod17_range : ∀ t : Fin 16, ∀ a : Fin 17,
    t.val % 2 = 0 → a.val ≠ 0 →
    (5*((78*a.val)^t.val % 17)+2*(a.val^4 % 17)+15)%17 ∈
      ([1,2,3,5,6,7,8,9,10,11,12,14,16] : List Nat) := by decide

theorem mod17_reject_rows :
    ∀ j ∈ ([1,2,3,5,6,24,8,9,10,12,16] : List Nat),
      j+2 < 2*(17*j).divisors.card := by decide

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


theorem successor_excess {r n q T : ℕ}
    (hq : 0 < q) (hr : 0 < r) (h : r+T=n+2)
    (hs : r+q < n) (hlower : T < (r+q).divisors.card) :
    ¬ ShiftPass n := by
  intro hp
  have hu := hp (n-(r+q)) (by omega) (by omega)
  have hx : n-(n-(r+q))=r+q := by omega
  rw [hx] at hu
  omega

theorem growth_step {U p L L' : ℕ}
    (hp : 1 ≤ p) (h : 2*(U+1)^4 < L)
    (hscale : p^4*L ≤ L') : 2*(U*p+1)^4 < L' := by
  have hsum : U*p+1 ≤ p*(U+1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p U]
    omega
  have hpow : (U*p+1)^4 ≤ (p*(U+1))^4 := by gcongr
  rw [mul_pow] at hpow
  have hpos : 0 < p^4 := pow_pos (by omega) _
  have hm := Nat.mul_lt_mul_of_pos_left h hpos
  calc
    2*(U*p+1)^4 ≤ 2*(p^4*(U+1)^4) := Nat.mul_le_mul_left _ hpow
    _ = p^4*(2*(U+1)^4) := by ring
    _ < p^4*L := hm
    _ ≤ L' := hscale

theorem smooth_base : 2*(92021697855+1 : ℕ)^4 < 2^192 := by norm_num

theorem smooth_base_steps :
    ∀ p ∈ ([3,5,23,29,37,41,43,47] : List Nat), p^4 ≤ 2^64 := by decide

#print axioms cube_mod7
#print axioms cube_mod13
#print axioms q5_fourth_mod13
#print axioms q3_fourth_mod5
#print axioms q5_mod17_range
#print axioms mod17_reject_rows
#print axioms reject_known_factor
#print axioms successor_excess
#print axioms growth_step
#print axioms smooth_base
#print axioms smooth_base_steps
end W13Q3Q5DegreeFour
