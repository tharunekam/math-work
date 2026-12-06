import WindowResidues

/-! Independent variation of one row modulus. The proof of residue
realizability uses only the finite pigeonhole principle and coprime
cancellation. -/

namespace WindowResidues

private theorem surjective_on_fin {q : Nat} (f : Fin q → Fin q)
    (inj : Function.Injective f) : Function.Surjective f := by
  intro r
  classical
  apply Classical.byContradiction
  intro absent
  let image := (List.finRange q).map f
  have missing : r ∉ image := by
    intro hr
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hr
    exact absent ⟨a, ha⟩
  have distinct : image.Nodup := by
    change ((List.finRange q).map f).Pairwise (fun x y => x ≠ y)
    rw [List.pairwise_map]
    exact (List.nodup_finRange q).imp (fun h eq => h (inj eq))
  have small : (r :: image).length ≤ (List.finRange q).length :=
    (List.nodup_cons.mpr ⟨missing, distinct⟩).length_le_of_subset
      (fun _ _ => List.mem_finRange _)
  simp [image] at small
  omega

/-- Adding multiples of a period coprime to q runs through every residue at q. -/
theorem coprime_period_hits {q P m : Nat} (pos : 0 < q) (cop : Nat.Coprime q P)
    (r : Fin q) : ∃ k : Fin q, (m + P * k.val) % q = r.val := by
  let f (a : Fin q) : Fin q := ⟨(m + P * a.val) % q, Nat.mod_lt _ pos⟩
  have leOfEq (a b : Fin q) (eq : f a = f b) : a.val ≤ b.val := by
    have hz := Nat.sub_mod_eq_zero_of_mod_eq (congrArg Fin.val eq)
    change ((m + P * a.val) - (m + P * b.val)) % q = 0 at hz
    rw [Nat.add_sub_add_left, ← Nat.mul_sub] at hz
    have divisible := cop.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hz)
    have zero := Nat.eq_zero_of_dvd_of_lt divisible (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)
    omega
  have inj : Function.Injective f := fun a b eq =>
    Fin.ext (Nat.le_antisymm (leOfEq a b eq) (leOfEq b a eq.symm))
  obtain ⟨k, hk⟩ := surjective_on_fin f inj r
  exact ⟨k, congrArg Fin.val hk⟩

private theorem common_coprime_period (q : Nat) (rows : List Nat)
    (cop : ∀ d ∈ rows, Nat.Coprime q d) :
    ∃ P, Nat.Coprime q P ∧ ∀ d ∈ rows, d ∣ P := by
  induction rows with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons d rows ih =>
    obtain ⟨P, hP, divides⟩ := ih (fun e he => cop e (List.mem_cons_of_mem _ he))
    refine ⟨d * P, (cop d (List.mem_cons_self ..)).mul_right hP, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with eq | he
    · exact eq ▸ Nat.dvd_mul_right d P
    · exact Nat.dvd_mul_left_of_dvd (divides e he) d

/-- Sharing a residue with every other row places no restriction on the
deleted residue when its modulus is coprime to every retained modulus. -/
theorem coprime_row_realizes {n m : Nat} (q : Fin n)
    (cop : ∀ i : Fin n, i ≠ q → Nat.Coprime (q.val + 1) (i.val + 1))
    (r : Fin (q.val + 1)) :
    ∃ m', (∀ i : Fin n, i ≠ q → m % (i.val + 1) = m' % (i.val + 1)) ∧
      m' % (q.val + 1) = r.val := by
  let rows := (List.finRange n).filter (fun i => decide (i ≠ q))
  let moduli := rows.map (fun i => i.val + 1)
  have coprime : ∀ d ∈ moduli, Nat.Coprime (q.val + 1) d := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
    have hi' : i ≠ q := of_decide_eq_true (List.mem_filter.mp hi).2
    exact cop i hi'
  obtain ⟨P, hP, multiple⟩ := common_coprime_period _ moduli coprime
  obtain ⟨k, hk⟩ := coprime_period_hits (m := m) (Nat.succ_pos _) hP r
  refine ⟨m + P * k.val, ?_, hk⟩
  intro i hi
  have mem : i ∈ rows := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
  have hd : (i.val + 1) ∣ P := multiple _ (List.mem_map.mpr ⟨i, mem, rfl⟩)
  obtain ⟨t, ht⟩ := hd
  rw [ht, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem coprime_row_all_windows_iff_cover {n m L : Nat} (q : Fin n)
    (cop : ∀ i : Fin n, i ≠ q → Nat.Coprime (q.val + 1) (i.val + 1)) :
    (∀ m', (∀ i : Fin n, i ≠ q → m % (i.val + 1) = m' % (i.val + 1)) →
      Matching (@DvdEdge n L m')) ↔
    (∀ r : Fin (q.val + 1), ∃ s : Slot L,
      (r.val + s.val) % (q.val + 1) = 0 ∧ CanLeave (DvdEdge m) q s) :=
  all_windows_iff_cover q (coprime_row_realizes q cop)

/-- If q+1 has no positive proper divisors except one and exceeds half
the total row count, its residue may be checked independently of all others.
The divisor property here is the usual prime divisor characterization. -/
theorem large_prime_row_iff_cover {n m L : Nat} (q : Fin n)
    (large : n < 2 * (q.val + 1))
    (prime_divisors : ∀ d, d ∣ q.val + 1 → d = 1 ∨ d = q.val + 1) :
    (∀ m', (∀ i : Fin n, i ≠ q → m % (i.val + 1) = m' % (i.val + 1)) →
      Matching (@DvdEdge n L m')) ↔
    (∀ r : Fin (q.val + 1), ∃ s : Slot L,
      (r.val + s.val) % (q.val + 1) = 0 ∧ CanLeave (DvdEdge m) q s) := by
  apply coprime_row_all_windows_iff_cover
  intro i hi
  let d := Nat.gcd (q.val + 1) (i.val + 1)
  have left : d ∣ q.val + 1 := Nat.gcd_dvd_left _ _
  have right : d ∣ i.val + 1 := Nat.gcd_dvd_right _ _
  rcases prime_divisors d left with one | full
  · exact one
  · exact False.elim (large_modulus_not_dvd_other q i large hi (full ▸ right))

#print axioms large_prime_row_iff_cover
#print axioms coprime_period_hits
#print axioms coprime_row_realizes
#print axioms coprime_row_all_windows_iff_cover

end WindowResidues
