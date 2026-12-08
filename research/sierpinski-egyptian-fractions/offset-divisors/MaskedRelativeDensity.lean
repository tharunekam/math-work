import FixedOffsetDensity

/-! Relative natural density for the actual 25 residue masks from the
registered Sierpiński R2 reduction. The denominator of the proportion counts
all integers passing the base progression, the threshold and every mask. -/
namespace Sierpinski.MaskedRelativeDensity
open FixedOffsetDensity

def masks : List (ℕ × ℕ) :=
  [(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)]

def period : ℕ := 24086861635998217134566647194156270819875311486380

/-- The actual first residue is retained by every one of the 25 bitmaps. -/
theorem table_spec : 278460 ∣ period ∧
    ∀ v ∈ masks, 1<v.1 ∧ v.1∣period ∧ v.2.testBit 1=true := by
  decide +kernel

def masked (p : ℕ) : Prop :=
  1000000000000000<p ∧ p%278460=1 ∧
    masks.all (fun v => v.2.testBit (p%v.1))=true

theorem progression (j : ℕ) : masked (period*(j+1)+1) := by
  have hT : 1000000000000000<period := by decide
  have hj := Nat.mul_le_mul_left period (show 1≤j+1 by omega)
  have res (q : ℕ) (hq : 1<q) (hd : q∣period) :
      (period*(j+1)+1)%q=1 := by
    have hp : q∣period*(j+1) := dvd_mul_of_dvd_left hd _
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hp,Nat.mod_eq_of_lt hq,Nat.zero_add,
      Nat.mod_eq_of_lt hq]
  refine ⟨by simp only [Nat.mul_one] at hj; omega,
    res 278460 (by decide) table_spec.1,List.all_eq_true.mpr ?_⟩
  intro v hv
  obtain ⟨hlo,hd,hbit⟩ := table_spec.2 v hv
  simpa only [res v.1 hlo hd] using hbit

noncomputable def candidates (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter masked

noncomputable def exceptions (N : ℕ) : Finset ℕ := by
  classical
  exact (candidates N).filter (fun p => ¬boundedDivisors p)

/-- The single admitted progression supplies a uniform positive lower bound
for the denominator in the relative proportion. -/
theorem candidate_count (N : ℕ) (hN : 2*period≤N) :
    N≤4*period*(candidates N).card := by
  classical
  have hT : 1<period := by decide
  have hpos : 0<2*period := by omega
  have hj : (Finset.range (N/(2*period))).card ≤ (candidates N).card := by
    apply Finset.card_le_card_of_injOn (fun j => period*(j+1)+1)
    · intro j hj
      have hle : j+1≤N/(2*period) := Finset.mem_range.mp hj
      have hn := (Nat.le_div_iff_mul_le hpos).mp hle
      have hj' := Nat.mul_le_mul_left period (show 1≤j+1 by omega)
      have he : (j+1)*(2*period)=period*(j+1)+period*(j+1) := by ring
      simp only [Nat.mul_one] at hj'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),progression j⟩
    · intro i _ j _ hij
      change period*(i+1)+1=period*(j+1)+1 at hij
      have he : period*(i+1)=period*(j+1) := by omega
      have h := Nat.eq_of_mul_eq_mul_left (show 0<period by omega) he
      omega
  simp only [Finset.card_range] at hj
  have hq : 1≤N/(2*period) := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hN)
  have hd := Nat.mod_add_div N (2*period)
  have hr := Nat.mod_lt N hpos
  have he : 2*period ≤ (2*period)*(N/(2*period)) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*period) hq
  calc
    N ≤ (2*period)*(N/(2*period))+(2*period)*(N/(2*period)) := by omega
    _ = 4*period*(N/(2*period)) := by ring
    _ ≤ 4*period*(candidates N).card := Nat.mul_le_mul_left _ hj

theorem failure_count (N : ℕ) : (exceptions N).card≤(denominatorFailures N).card := by
  classical
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm,hno⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr,hbig,hbase,_⟩ := Finset.mem_filter.mp hm
  have h5 := Nat.mod_mod_of_dvd p (show 5∣278460 by decide)
  rw [hbase] at h5
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _,Finset.mem_range.mp hr⟩,
    by omega,by omega,hno⟩

/-- The relative proportion failing the registered bounded-divisor conclusion
among the base progression, numerical threshold and all actual masks tends to zero. -/
theorem masked_bounded_divisors_density_one (eps : ℝ) (heps : 0<eps) :
    ∃ N₀ : ℕ, ∀ N≥N₀, ((exceptions N).card : ℝ) ≤ eps*(candidates N).card := by
  have hT : 0<period := by decide
  have hC : (0:ℝ)<4*(period:ℝ) := by positivity
  obtain ⟨K,hK⟩ := bounded_divisors_density_one (eps/(4*(period:ℝ))) (div_pos heps hC)
  refine ⟨max K (2*period),?_⟩
  intro N hN
  have hc : (N:ℝ)≤4*(period:ℝ)*((candidates N).card:ℝ) := by
    exact_mod_cast candidate_count N ((le_max_right _ _).trans hN)
  have hf : ((exceptions N).card:ℝ)≤(denominatorFailures N).card := by
    exact_mod_cast failure_count N
  calc
    ((exceptions N).card:ℝ) ≤ (denominatorFailures N).card := hf
    _ ≤ eps/(4*(period:ℝ))*N := hK N ((le_max_left _ _).trans hN)
    _ ≤ eps/(4*(period:ℝ))*(4*(period:ℝ)*((candidates N).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hc (div_nonneg heps.le hC.le)
    _ = eps*(candidates N).card := by rw [←mul_assoc,div_mul_cancel₀ _ hC.ne']

end Sierpinski.MaskedRelativeDensity
