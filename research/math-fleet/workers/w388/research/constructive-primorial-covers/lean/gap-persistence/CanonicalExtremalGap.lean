import FormalConjectures.ErdosProblems.«687»
import CanonicalGapPersistence
import ExtremalGap

namespace W388GapPersistence

private theorem negative_class (a p : Nat) (positive : 0 < p) :
    a + (p-a%p) ≡ 0 [MOD p] := by
  calc
    a + (p-a%p) ≡ (a%p) + (p-a%p) [MOD p] := (Nat.mod_modEq a p).symm.add_right _
    _ = p := by have := Nat.mod_lt a positive; omega
    _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)

/-- CRT translates every choice of forbidden residues into the ordinary
    nonunits of the actual prime product. The reverse translation takes
    the additive inverse of the anchor separately at each prime. -/
theorem covered_iff_nonunit_run (x length : Nat) :
    Green46.IsCoveredByResidues x length ↔ ∃ a, NonunitRun (primorial x) a length := by
  constructor
  · rintro ⟨classes,cover⟩
    let primes := (Finset.range (x+1)).filter Nat.Prime
    have nz : ∀ p ∈ primes, (fun n : Nat => n) p ≠ 0 :=
      fun _ h => (Finset.mem_filter.mp h).2.ne_zero
    have cop : Set.Pairwise (primes : Set Nat) (Function.onFun Nat.Coprime fun p : Nat => p) :=
      fun _ hp _ hq ne =>
        (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr ne
    let a := Nat.chineseRemainderOfFinset (fun p => p - classes p % p) (fun p => p) primes nz cop
    refine ⟨(a : Nat),?_⟩
    intro i low high unit
    obtain ⟨p,bound,prime,site⟩ := cover i (Finset.mem_Icc.mpr ⟨low,high⟩)
    have member : p ∈ primes := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime⟩
    have zero : (a : Nat)+i ≡ 0 [MOD p] :=
      ((a.2 p member).add site).trans (by simpa only [Nat.add_comm] using negative_class (classes p) p prime.pos)
    have one := Nat.dvd_gcd (prime.dvd_primorial_iff.mpr bound) (Nat.modEq_zero_iff_dvd.mp zero)
    rw [unit.gcd_eq_one] at one
    exact prime.not_dvd_one one
  · rintro ⟨a,cover⟩
    refine ⟨fun p => p-a%p,?_⟩
    intro i hi
    have nonunit := cover i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    obtain ⟨p,prime,pg⟩ := Nat.exists_prime_and_dvd
      (show (primorial x).gcd (a+i) ≠ 1 from nonunit)
    have first := pg.trans (Nat.gcd_dvd_left (primorial x) (a+i))
    have second := pg.trans (Nat.gcd_dvd_right (primorial x) (a+i))
    exact ⟨p,prime.dvd_primorial_iff.mp first,prime,
      Nat.ModEq.add_left_cancel' a ((Nat.modEq_zero_iff_dvd.mpr second).trans
        (negative_class a p prime.pos).symm)⟩

private theorem greatest_cover (x : Nat) :
    IsGreatest {n : Nat | Green46.IsCoveredByResidues x n} (Erdos687.Y x) := by
  have nonempty : Set.Nonempty {n : Nat | Green46.IsCoveredByResidues x n} := by
    refine ⟨0,fun _ => 0,?_⟩
    intro i h
    have := Finset.mem_Icc.mp h
    omega
  have bound : BddAbove {n : Nat | Green46.IsCoveredByResidues x n} :=
    ⟨primorial x,fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩
  exact ⟨Nat.sSup_mem nonempty bound,fun _ h => le_csSup bound h⟩

/-- For cutoffs at least three, the largest ordinary consecutive gap in
    the prime-product catalogue is exactly one plus the extremal covering
    length. A gap across the end of a period has width two and hence cannot
    affect this identification. -/
theorem maxGap_primorial_eq_Y_succ {x : Nat} (large : 3 ≤ x) :
    Erdos854.maxGap (primorial x) = Erdos687.Y x + 1 := by
  have best := greatest_cover x
  have m2 : 2 ≤ primorial x := Nat.le_of_dvd (primorial_pos _) (Nat.prime_two.dvd_primorial_iff.mpr (by omega))
  have three : Green46.IsCoveredByResidues 3 3 := Erdos687.Y_three ▸ (greatest_cover 3).1
  have length : 2 ≤ Erdos687.Y x := by
    obtain ⟨classes,cover⟩ := three
    have hx : Green46.IsCoveredByResidues x 3 := by
      refine ⟨classes,?_⟩
      intro i hi
      obtain ⟨p,b,prime,congr⟩ := cover i hi
      exact ⟨p,b.trans large,prime,congr⟩
    have := best.2 hx
    omega
  apply Nat.le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro d hd
    obtain ⟨a,b,gap,eq⟩ := canonical_gap_iff.mp hd
    have run := gap_interior gap
    have bound := best.2 ((covered_iff_nonunit_run x _).mpr ⟨a,run⟩)
    change d ≤ _
    omega
  · obtain ⟨a,run⟩ := (covered_iff_nonunit_run x _).mp best.1
    have longest : ∀ b, ¬ NonunitRun (primorial x) b (Erdos687.Y x+1) := by
      intro b longer
      have := best.2 ((covered_iff_nonunit_run x _).mpr ⟨b,longer⟩)
      omega
    have gap := extremal_ordinary_gap m2 length run longest
    have member : Erdos687.Y x+1 ∈ Erdos854.gapSet (primorial x) :=
      canonical_gap_iff.mpr ⟨_,_,gap,by omega⟩
    exact Finset.le_sup (f := id) member

#print axioms covered_iff_nonunit_run
#print axioms maxGap_primorial_eq_Y_succ

end W388GapPersistence
