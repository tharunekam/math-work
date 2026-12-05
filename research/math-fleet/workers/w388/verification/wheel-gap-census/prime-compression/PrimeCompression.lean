import AdmissibleIncrement
import FormalConjectures.ErdosProblems.«970»

/-! An arbitrary set of prime moduli can be converted into a bounded-cutoff cover
by retaining its small rows and assigning one fresh row to each remaining site. -/

namespace WheelPrimeCompression

open WheelAdmissible

abbrev RowsCover (P : Finset ℕ) (a : ℕ → ℕ) (H : ℕ) : Prop :=
  ∀ n ∈ Finset.Icc 1 H, ∃ q ∈ P, n ≡ a q [MOD q]

/-- A survivor is encoded by its chosen large row and its zero-based quotient on that row. -/
theorem residual_card {P : Finset ℕ} {a : ℕ → ℕ} {H u : ℕ}
    (primes : ∀ q ∈ P, q.Prime) (covered : RowsCover P a H) :
    (residual a u 0 H).card ≤ (P.filter (fun q => u < q)).card * ((H-1)/(u+1)+1) := by
  classical
  let S := residual a u 0 H
  let T := P.filter (fun q => u < q)
  let B := (H-1)/(u+1)+1
  have info (n : S) : 1 ≤ n.1 ∧ n.1 ≤ H ∧ ¬ Hits a u n.1 := by
    have hn := mem_residual.mp n.2
    exact ⟨by omega, by simpa only [Nat.zero_add] using hn.2.1, hn.2.2⟩
  have hit (n : S) : ∃ q ∈ T, n.1 ≡ a q [MOD q] := by
    obtain ⟨q,hq,con⟩ := covered n.1 (Finset.mem_Icc.mpr ⟨(info n).1,(info n).2.1⟩)
    have large : u < q := by
      by_contra! small
      exact (info n).2.2 ⟨q,small,primes q hq,con⟩
    exact ⟨q,Finset.mem_filter.mpr ⟨hq,large⟩,con⟩
  let q (n : S) := (hit n).choose
  have spec (n : S) : q n ∈ T ∧ n.1 ≡ a (q n) [MOD q n] := (hit n).choose_spec
  have bound (n : S) : (n.1-1)/(q n) < B := by
    apply Nat.lt_succ_of_le
    exact Nat.div_le_div (Nat.sub_le_sub_right (info n).2.1 1)
      (Finset.mem_filter.mp (spec n).1).2 (Nat.succ_ne_zero u)
  let f (n : S) : T × Fin B := (⟨q n,(spec n).1⟩, ⟨(n.1-1)/(q n),bound n⟩)
  have inj : Function.Injective f := by
    intro n m same
    have row : q n = q m := congrArg (fun t : T × Fin B => t.1.val) same
    have block : (n.1-1)/(q n) = (m.1-1)/(q m) :=
      congrArg (fun t : T × Fin B => t.2.val) same
    rw [row] at block
    have con : n.1 ≡ m.1 [MOD q m] := by
      have left := (spec n).2
      rw [row] at left
      exact left.trans (spec m).2.symm
    have rems : (n.1-1) % q m = (m.1-1) % q m :=
      Nat.ModEq.sub_right (info n).1 (info m).1 con
    have recover : n.1-1 = m.1-1 := calc
      n.1-1 = (n.1-1) % q m + q m * ((n.1-1)/(q m)) := (Nat.mod_add_div _ _).symm
      _ = (m.1-1) % q m + q m * ((m.1-1)/(q m)) := by rw [rems,block]
      _ = m.1-1 := Nat.mod_add_div _ _
    apply Subtype.ext
    have hn := (info n).1
    have hm := (info m).1
    omega
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

theorem to_cutoff {P R : Finset ℕ} {a : ℕ → ℕ} {H u z : ℕ}
    (primes : ∀ q ∈ P, q.Prime) (covered : RowsCover P a H) (uz : u ≤ z)
    (fresh : ∀ q ∈ R, u < q ∧ q ≤ z ∧ q.Prime)
    (capacity : (P.filter (fun q => u < q)).card * ((H-1)/(u+1)+1) ≤ R.card) :
    H ≤ Erdos687.Y z := by
  have empty : ∀ n ∈ Finset.Icc 1 0, Hits a u n := by
    intro n hn
    have hh := Finset.mem_Icc.mp hn
    omega
  obtain ⟨b,_,hb⟩ := patch (N := 0) (L := H) uz empty fresh
    ((residual_card primes covered).trans capacity)
  change H ≤ sSup {n : ℕ | Green46.IsCoveredByResidues z n}
  apply le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues z n})
  · exact ⟨primorial z, fun _ hn => (Erdos687.lt_primorial_of_isCoveredByResidues hn).le⟩
  · exact ⟨b,by simpa only [Nat.zero_add] using hb⟩

/-- Translating an integer interval, including negative starting integers, creates
one natural residue modulo each prime divisor of the actual Jacobsthal modulus. -/
theorem rows_of_coprime_free {m H : ℕ} {t : ℤ} (hm : 0 < m)
    (bad : ∀ i : ℕ, i < H → ¬ (t + i).natAbs.Coprime m) :
    ∃ a : ℕ → ℕ, RowsCover m.primeFactors a H := by
  let a (q : ℕ) := ((1-t) % (q : ℤ)).toNat
  refine ⟨a,?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  obtain ⟨q,hq,absdiv,divm⟩ :=
    Nat.Prime.not_coprime_iff_dvd.mp (bad (n-1) (by omega))
  have divi : (q : ℤ) ∣ t + ((n-1 : ℕ) : ℤ) :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr absdiv)
  have offset : (1-t)-(n : ℤ) = -(t + ((n-1 : ℕ) : ℤ)) := by omega
  have con : (n : ℤ) ≡ 1-t [ZMOD (q : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [offset]
    exact dvd_neg.mpr divi
  have nonneg : 0 ≤ (1-t) % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne_zero)
  refine ⟨q,hq.mem_primeFactors divm hm.ne',Int.natCast_modEq_iff.mp ?_⟩
  change (n : ℤ) % (q : ℤ) = (a q : ℤ) % (q : ℤ)
  simpa only [a,Int.toNat_of_nonneg nonneg,Int.emod_emod] using
    (show (n : ℤ) % (q : ℤ) = (1-t) % (q : ℤ) from con)

/-- Exact reverse conversion for the two pinned Formal Conjectures definitions. -/
theorem jacobsthal_le_of_reserve {R : Finset ℕ} {k u z : ℕ}
    (uz : u ≤ z) (fresh : ∀ q ∈ R, u < q ∧ q ≤ z ∧ q.Prime)
    (capacity : k * (Erdos687.Y z/(u+1)+1) ≤ R.card) :
    Erdos970.jacobsthalFunction k ≤ Erdos687.Y z + 1 := by
  classical
  let H := Erdos687.Y z + 1
  have uniform : Erdos970.IsJacobsthalBound k H := by
    intro m hm size t
    by_contra no
    have bad (i : ℕ) (hi : i < H) : ¬ (t + i).natAbs.Coprime m := fun h => no ⟨i,hi,h⟩
    obtain ⟨a,cover⟩ := rows_of_coprime_free hm bad
    have few : (m.primeFactors.filter (fun q => u < q)).card ≤ k :=
      (Finset.card_filter_le _ _).trans size
    have room : (m.primeFactors.filter (fun q => u < q)).card * ((H-1)/(u+1)+1) ≤ R.card := by
      apply (Nat.mul_le_mul_right _ few).trans
      simpa only [H,Nat.add_sub_cancel] using capacity
    have impossible : H ≤ Erdos687.Y z := to_cutoff
      (fun _ hq => Nat.prime_of_mem_primeFactors hq) cover uz fresh room
    dsimp [H] at impossible
    omega
  exact csInf_le (s := {m : ℕ | Erdos970.IsJacobsthalBound k m})
    ⟨0,fun _ _ => Nat.zero_le _⟩ uniform

#print axioms residual_card
#print axioms to_cutoff
#print axioms rows_of_coprime_free
#print axioms jacobsthal_le_of_reserve

end WheelPrimeCompression
