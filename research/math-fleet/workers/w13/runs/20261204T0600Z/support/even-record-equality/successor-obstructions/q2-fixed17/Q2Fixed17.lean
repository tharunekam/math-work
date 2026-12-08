import Mathlib
namespace W13Q2Fixed17

-- Finite modular cores; ordinary-math bridge and all-shift classification in README.
-- Draft only: not compiled in this environment.
theorem mod31_t19 : ∀ a : Fin 31, a.val ≠ 0 →
    (2 * (6^18 % 31) + 2*(a.val^6 % 31)+29)%31 ∈
      ([1,2,4,8,16] : List Nat) := by decide

theorem mod31_t29 : ∀ a : Fin 31, a.val ≠ 0 →
    (2 * (6^28 % 31) + 2*(a.val^6 % 31)+29)%31 ∈
      ([2,18,19,21,25] : List Nat) := by decide

theorem rejected31_rows :
    ∀ j ∈ ([1,2,4,8,16,18] : List Nat),
      j+2 < 2*(31*j).divisors.card := by decide

theorem lifted17_rows :
    ∀ j ∈ ([14,28,30] : List Nat),
      j+2 < 2*(289*j).divisors.card := by decide

theorem lifted17_residues :
    ∀ a : Fin 289, a.val ∈ ([45,244,37,252,123,166] : List Nat) →
    (2*(a.val^6 % 289)+287)%289 ∈ ([14,28,30] : List Nat) := by decide

-- Standalone copy of previously verified divisor pairing proof from W13 Mod17BranchPrime.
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

theorem reject_31_residue {n j : ℕ}
    (hw : 720720 ∣ n) (hn : n % 31 = j % 31)
    (hj : j ∈ ([1,2,4,8,16,18] : List ℕ))
    (hsize : 1000000 < n) (hpass : ShiftPass n) : False := by
  have hfinite : ∀ j ∈ ([1,2,4,8,16,18] : List ℕ),
      0 < j ∧ j ∣ 720720 ∧ Nat.Coprime j 31 ∧
        (31*j)*(31*j)+j ≤ 1000000 := by decide
  obtain ⟨hjpos,hjd,hcop,hs⟩ := hfinite j hj
  have h31 : n ≡ j [MOD 31] := hn
  have hd : j*31 ∣ n-j :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub (hjd.trans hw) (dvd_refl j)) h31.symm.dvd'
  apply reject_known_factor hpass hjpos (d:=31*j)
  · omega
  · simpa [Nat.mul_comm] using hd
  · exact rejected31_rows j hj

theorem reject_289_residue {n j : ℕ}
    (hw : 720720 ∣ n) (hn : n % 289 = j % 289)
    (hj : j ∈ ([14,28,30] : List ℕ))
    (hsize : 100000000 < n) (hpass : ShiftPass n) : False := by
  have hfinite : ∀ j ∈ ([14,28,30] : List ℕ),
      0 < j ∧ j ∣ 720720 ∧ Nat.Coprime j 289 ∧
        (289*j)*(289*j)+j ≤ 100000000 := by decide
  obtain ⟨hjpos,hjd,hcop,hs⟩ := hfinite j hj
  have h289 : n ≡ j [MOD 289] := hn
  have hd : j*289 ∣ n-j :=
    hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub (hjd.trans hw) (dvd_refl j)) h289.symm.dvd'
  apply reject_known_factor hpass hjpos (d:=289*j)
  · omega
  · simpa [Nat.mul_comm] using hd
  · exact lifted17_rows j hj

#print axioms reject_known_factor
#print axioms reject_31_residue
#print axioms reject_289_residue
#print axioms mod31_t19
#print axioms mod31_t29
#print axioms rejected31_rows
#print axioms lifted17_rows
#print axioms lifted17_residues
end W13Q2Fixed17
