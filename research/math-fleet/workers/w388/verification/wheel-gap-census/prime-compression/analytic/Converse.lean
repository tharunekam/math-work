import NearLinear

/-! The converse comparison for the signed-interval Jacobsthal definition.
The coarse primorial bound is used only to prove nonempty infimum attainment. -/

namespace WheelPrimeCompression

open Filter Asymptotics WheelAdmissible

theorem uniform_primorial_bound (k : ℕ) :
    Erdos970.IsJacobsthalBound k ((k+1)*primorial k) := by
  classical
  intro m hm size t
  by_contra no
  have bad (i : ℕ) (hi : i < (k+1)*primorial k) :
      ¬(t+i).natAbs.Coprime m := fun h => no ⟨i,hi,h⟩
  obtain ⟨a,cover⟩ := rows_of_coprime_free hm bad
  have hole : ∃ b ∈ Finset.Icc 1 (primorial k), ¬Hits a k b := by
    by_contra! all
    exact lt_irrefl _ (Erdos687.lt_primorial_of_isCoveredByResidues
      (show Green46.IsCoveredByResidues k (primorial k) from ⟨a,all⟩))
  obtain ⟨b,hb,miss⟩ := hole
  obtain ⟨blo,bhi⟩ := Finset.mem_Icc.mp hb
  let point (i : Fin (k+1)) := b + primorial k * i.val
  have inside (i : Fin (k+1)) : point i ∈ Finset.Icc 1 ((k+1)*primorial k) := by
    apply Finset.mem_Icc.mpr
    refine ⟨blo.trans (Nat.le_add_right _ _),?_⟩
    have step := Nat.mul_le_mul_left (primorial k) (show i.val ≤ k from Nat.le_of_lt_succ i.isLt)
    dsimp [point]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k (primorial k)]
    omega
  let row (i : Fin (k+1)) := (cover (point i) (inside i)).choose
  have spec (i : Fin (k+1)) :
      row i ∈ m.primeFactors ∧ point i ≡ a (row i) [MOD row i] :=
    (cover (point i) (inside i)).choose_spec
  have large (i : Fin (k+1)) : k < row i := by
    by_contra! small
    have hp := Nat.prime_of_mem_primeFactors (spec i).1
    have div := hp.dvd_primorial_iff.mpr small
    have same : point i ≡ b [MOD row i] :=
      Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left div i.val)
    exact miss ⟨row i,small,hp,same.symm.trans (spec i).2⟩
  let f (i : Fin (k+1)) : m.primeFactors := ⟨row i,(spec i).1⟩
  have injection : Function.Injective f := by
    intro i j same
    have eq : row i = row j := congrArg Subtype.val same
    have h := (spec i).2
    rw [eq] at h
    have congr := Nat.ModEq.add_left_cancel' b (h.trans (spec j).2.symm)
    have hp := Nat.prime_of_mem_primeFactors (spec j).1
    have cop : (row j).Coprime (primorial k) :=
      hp.coprime_iff_not_dvd.mpr (fun dv => (Nat.not_le_of_lt (large j)) (hp.dvd_primorial_iff.mp dv))
    have same_index := Nat.ModEq.cancel_left_of_coprime cop congr
    apply Fin.ext
    exact same_index.eq_of_lt_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) (large j))
      (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) (large j))
  have count : k+1 ≤ m.primeFactors.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f injection
  omega

theorem jacobsthal_attained (k : ℕ) :
    Erdos970.IsJacobsthalBound k (Erdos970.jacobsthalFunction k) :=
  Nat.sInf_mem (s := {H : ℕ | Erdos970.IsJacobsthalBound k H})
    ⟨_,uniform_primorial_bound k⟩

/-- The signed initial point 1 − t translates the entire cutoff cover to one
interval with no unit modulo the primorial. -/
theorem covered_lt_uniform {x H k J : ℕ} (cover : Green46.IsCoveredByResidues x H)
    (budget : (Nat.primesLE x).card ≤ k) (bound : Erdos970.IsJacobsthalBound k J) :
    H < J := by
  classical
  by_contra! long
  obtain ⟨a,ha⟩ := cover
  let S := Nat.primesLE x
  have nz : ∀ p ∈ S, (fun p : ℕ => p) p ≠ 0 := fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have cop : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ => p) :=
    fun p hp q hq ne => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr ne
  let t := Nat.chineseRemainderOfFinset a (fun p : ℕ => p) S nz cop
  have few : (primorial x).primeFactors.card ≤ k := by simpa only [primeFactors_primorial] using budget
  obtain ⟨i,hi,good⟩ := bound (primorial x) (primorial_pos x) few (1-(t.1:ℤ))
  obtain ⟨p,hpx,prime,hit⟩ := ha (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have member : p ∈ S := Nat.mem_primesLE.mpr ⟨hpx,prime⟩
  have con : i+1 ≡ t.1 [MOD p] := hit.trans (t.2 p member).symm
  have intcon := Int.natCast_modEq_iff.mpr con
  have divides := Int.modEq_iff_dvd.mp intcon
  have difference : (1-(t.1:ℤ)+(i:ℤ)) = -((t.1:ℤ)-((i+1:ℕ):ℤ)) := by omega
  have absdiv : p ∣ (1-(t.1:ℤ)+(i:ℤ)).natAbs := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    rw [difference]
    exact dvd_neg.mpr divides
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,prime,absdiv,prime.dvd_primorial_iff.mpr hpx⟩) good

theorem Y_lt_jacobsthal {x k : ℕ} (budget : (Nat.primesLE x).card ≤ k) :
    Erdos687.Y x < Erdos970.jacobsthalFunction k := by
  have nonempty : Set.Nonempty {n : ℕ | Green46.IsCoveredByResidues x n} := by
    refine ⟨0,fun _ => 0,?_⟩
    intro n hn
    have h := Finset.mem_Icc.mp hn
    omega
  have finite : BddAbove {n : ℕ | Green46.IsCoveredByResidues x n} :=
    ⟨primorial x,fun _ hn => (Erdos687.lt_primorial_of_isCoveredByResidues hn).le⟩
  have attained : Green46.IsCoveredByResidues x (Erdos687.Y x) :=
    Nat.sSup_mem (s := {n : ℕ | Green46.IsCoveredByResidues x n}) nonempty finite
  exact covered_lt_uniform attained budget (jacobsthal_attained k)

theorem near_linear_Y_iff_near_linear_jacobsthal :
    NearLinear Erdos687.Y ↔ NearLinear Erdos970.jacobsthalFunction := by
  refine ⟨near_linear_jacobsthal_of_near_linear_Y,?_⟩
  intro h ε hε
  apply (show (fun x : ℕ => (Erdos687.Y x : ℝ)) =O[atTop]
      (fun x : ℕ => (Erdos970.jacobsthalFunction x : ℝ)) from ?_).trans (h ε hε)
  apply isBigO_iff.mpr
  refine ⟨1,Filter.Eventually.of_forall fun x => ?_⟩
  have budget : (Nat.primesLE x).card ≤ x := by
    have subset : Nat.primesLE x ⊆ Finset.Icc 1 x := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,Nat.le_of_mem_primesLE hp⟩
    simpa using Finset.card_le_card subset
  have bound : (Erdos687.Y x : ℝ) ≤ (Erdos970.jacobsthalFunction x : ℝ) := by
    exact_mod_cast (Y_lt_jacobsthal budget).le
  simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ Erdos687.Y x by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ Erdos970.jacobsthalFunction x by positivity)] using bound

#print axioms uniform_primorial_bound
#print axioms jacobsthal_attained
#print axioms covered_lt_uniform
#print axioms Y_lt_jacobsthal
#print axioms near_linear_Y_iff_near_linear_jacobsthal

end WheelPrimeCompression
