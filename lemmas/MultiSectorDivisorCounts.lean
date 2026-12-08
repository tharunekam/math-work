import MultiSectorCoefficientIdentity

namespace MultiSectorDivisorCounts

open MultiSectorCoefficientIdentity

/-- Divisor indices correspond precisely to ordinary divisibility for positive n. -/
theorem mem_divisors {n d : Nat} (hn : 0 < n) : d ∈ divisors n ↔ 0 < d ∧ d ∣ n := by
  rw [divisors_eq]
  constructor
  · intro h
    obtain ⟨hr, hz⟩ := List.mem_filter.mp h
    obtain ⟨k, _, he⟩ := List.mem_range'.mp hr
    exact ⟨by omega, Nat.dvd_iff_mod_eq_zero.mpr (beq_iff_eq.mp hz)⟩
  · rintro ⟨hd, hdn⟩
    have hle := Nat.le_of_dvd hn hdn
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨d-1, by omega, by omega⟩,
      beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp hdn)⟩

/-- The full set of divisor counts for odd inputs in the specified range. -/
def counts : List Nat := [1,2,3,4,5,6,7,8,9,10,12,16]

private def valid (i : Nat) : Prop :=
  let n := 2*i+1
  (divisors n).length ∈ counts ∧ (divisors n).length ≤ 16 ∧
    ((divisors n).length = 16 ↔ n = 945)

private instance (i : Nat) : Decidable (valid i) := by unfold valid; infer_instance

private theorem join {a b c : Nat} (first : ∀ i : Fin b, valid (a+i.val))
    (last : ∀ i : Fin c, valid ((a+b)+i.val)) : ∀ i : Fin (b+c), valid (a+i.val) := by
  intro i
  by_cases h : i.val < b
  · exact first ⟨i.val,h⟩
  · have eq : a+b+(i.val-b) = a+i.val := by omega
    simpa only [Fin.val_mk,eq] using last ⟨i.val-b,by omega⟩

set_option maxRecDepth 5000 in
private theorem block0 : ∀ i : Fin 25, valid (0+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block25 : ∀ i : Fin 25, valid (25+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block50 : ∀ i : Fin 25, valid (50+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block75 : ∀ i : Fin 25, valid (75+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block100 : ∀ i : Fin 25, valid (100+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block125 : ∀ i : Fin 25, valid (125+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block150 : ∀ i : Fin 25, valid (150+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block175 : ∀ i : Fin 25, valid (175+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block200 : ∀ i : Fin 25, valid (200+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block225 : ∀ i : Fin 25, valid (225+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block250 : ∀ i : Fin 25, valid (250+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block275 : ∀ i : Fin 25, valid (275+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block300 : ∀ i : Fin 25, valid (300+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block325 : ∀ i : Fin 25, valid (325+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block350 : ∀ i : Fin 25, valid (350+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block375 : ∀ i : Fin 25, valid (375+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block400 : ∀ i : Fin 25, valid (400+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block425 : ∀ i : Fin 25, valid (425+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block450 : ∀ i : Fin 25, valid (450+i.val) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem block475 : ∀ i : Fin 25, valid (475+i.val) := by decide +kernel

private theorem census : ∀ i : Fin 500, valid i.val := by
  simpa only [Nat.zero_add] using (join (a:=0) (b:=250) (c:=250) (join (a:=0) (b:=125) (c:=125) (join (a:=0) (b:=50) (c:=75) (join (a:=0) (b:=25) (c:=25) block0 block25) (join (a:=50) (b:=25) (c:=50) block50 (join (a:=75) (b:=25) (c:=25) block75 block100))) (join (a:=125) (b:=50) (c:=75) (join (a:=125) (b:=25) (c:=25) block125 block150) (join (a:=175) (b:=25) (c:=50) block175 (join (a:=200) (b:=25) (c:=25) block200 block225)))) (join (a:=250) (b:=125) (c:=125) (join (a:=250) (b:=50) (c:=75) (join (a:=250) (b:=25) (c:=25) block250 block275) (join (a:=300) (b:=25) (c:=50) block300 (join (a:=325) (b:=25) (c:=25) block325 block350))) (join (a:=375) (b:=50) (c:=75) (join (a:=375) (b:=25) (c:=25) block375 block400) (join (a:=425) (b:=25) (c:=50) block425 (join (a:=450) (b:=25) (c:=25) block450 block475)))))

theorem count_spec {n : Nat} (odd : n%2=1) (le : n≤999) :
    (divisors n).length ∈ counts ∧ (divisors n).length ≤ 16 ∧
    ((divisors n).length = 16 ↔ n = 945) := by
  have e : n = 2*(n/2)+1 := by omega
  simpa only [valid,Fin.val_mk,← e] using census ⟨n/2, by omega⟩

/-- Every listed count really occurs. -/
theorem attained {r : Nat} (hr : r ∈ counts) :
    ∃ n : Nat, n%2=1 ∧ n≤999 ∧ (divisors n).length=r := by
  have facts : ∀ r ∈ counts, ∃ n ∈ [1,3,9,15,81,45,729,105,225,405,315,945],
      n%2=1 ∧ n≤999 ∧ (divisors n).length=r := by decide +kernel
  obtain ⟨n, _, h⟩ := facts r hr
  exact ⟨n,h⟩

end MultiSectorDivisorCounts
