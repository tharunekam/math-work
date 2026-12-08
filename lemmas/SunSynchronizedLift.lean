module
prelude
public import Init.Data.List.Nat.Range
import Init.Data.List.Range
public import Init.Data.Nat.Coprime
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.RCases
import Init.ByCases
import Init.Data.List.Perm
import Init.Omega
import Init.Classical

public section
namespace SunSynchronizedLift

/-- If each of m rows forbids at most one of the m+1 trial lifts, then
one trial simultaneously clears every row. No decidability is required. -/
theorem synchronized_choice (m : Nat) (bad : Nat → Nat → Prop)
    (unique : ∀ i, i<m → ∀ a, a≤m → ∀ b, b≤m → bad i a → bad i b → a=b) :
    ∃ t, t≤m ∧ ∀ i, i<m → ¬ bad i t := by
  classical
  let chooseRow (i : Nat) := if h : ∃ t, t≤m ∧ bad i t then Classical.choose h else 0
  let listed := (List.range m).map chooseRow
  apply Classical.byContradiction
  intro no
  have sub : List.range (m+1) ⊆ listed := by
    intro t ht
    have le : t≤m := by have := List.mem_range.mp ht; omega
    have fails : ∃ i, i<m ∧ bad i t := by
      apply Classical.byContradiction
      intro h
      exact no ⟨t,le,fun i hi hit => h ⟨i,hi,hit⟩⟩
    obtain ⟨i,hi,hit⟩ := fails
    have ex : ∃ t, t≤m ∧ bad i t := ⟨t,le,hit⟩
    have picked := Classical.choose_spec ex
    apply List.mem_map.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    dsimp only [chooseRow]
    rw [dif_pos ex]
    exact unique i hi _ picked.1 _ le picked.2 hit
  have impossible := List.nodup_range.length_le_of_subset sub
  simp only [listed,List.length_range,List.length_map] at impossible
  omega

private theorem affine_injective_le {p A B u v : Nat} (unit : p.Coprime B)
    (small : u<p) (le : v≤u) (hu : p ∣ A+B*u) (hv : p ∣ A+B*v) : u=v := by
  have h := Nat.dvd_sub hu hv
  rw [Nat.add_sub_add_left,←Nat.mul_sub] at h
  have hd := unit.dvd_of_dvd_mul_left h
  by_cases eq : u=v
  · exact eq
  · have hle := Nat.le_of_dvd (by omega : 0<u-v) hd
    omega

/-- A unit affine obstruction deletes at most one trial from 0 through m
when p>m; m such congruences can therefore all be avoided at once. -/
theorem avoid_affine (m : Nat) (p A B : Nat → Nat)
    (large : ∀ i, i<m → m<p i) (unit : ∀ i, i<m → (p i).Coprime (B i)) :
    ∃ t, t≤m ∧ ∀ i, i<m → ¬ p i ∣ A i+B i*t := by
  apply synchronized_choice m (fun i t => p i ∣ A i+B i*t)
  intro i hi a ha b hb h₁ h₂
  have big := large i hi
  by_cases le : b≤a
  · exact affine_injective_le (unit i hi) (by omega) le h₁ h₂
  · exact (affine_injective_le (unit i hi) (by omega) (by omega : a≤b) h₂ h₁).symm

private theorem square_expansion {C x p l A t : Nat} (base : C+x^2=p*A) :
    C+(x+p*l*t)^2 = p*(A+(2*x*l)*t + p*((l*t)^2)) := by
  calc
    C+(x+p*l*t)^2 = (C+x^2) + p*((2*x*l)*t) + p*(p*((l*t)^2)) := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.two_mul]
      simp only [Nat.add_assoc,Nat.add_left_comm,Nat.mul_left_comm,Nat.mul_comm]
    _ = _ := by rw [base,Nat.mul_add,Nat.mul_add]

/-- Lift the shared coordinate by H*t, where H=pᵢ*lᵢ in every row.
The right-hand side of every row has exact pᵢ-adic valuation one at a single
common t≤m. The primes occur only to first powers in the required step H. -/
theorem simultaneous_square_lift (m x H : Nat) (p C l A : Nat → Nat)
    (large : ∀ i, i<m → m<p i)
    (step : ∀ i, i<m → H=p i*l i)
    (base : ∀ i, i<m → C i+x^2=p i*A i)
    (unit : ∀ i, i<m → (p i).Coprime (2*x*l i)) :
    ∃ t, t≤m ∧ ∀ i, i<m →
      p i ∣ C i+(x+H*t)^2 ∧ ¬ (p i)^2 ∣ C i+(x+H*t)^2 := by
  obtain ⟨t,ht,avoid⟩ := avoid_affine m p A (fun i => 2*x*l i) large unit
  refine ⟨t,ht,?_⟩
  intro i hi
  have exp := square_expansion (t:=t) (l:=l i) (base i hi)
  rw [step i hi,exp]
  refine ⟨Nat.dvd_mul_right _ _,?_⟩
  intro bad
  rw [Nat.pow_succ,Nat.pow_one] at bad
  have big := large i hi
  have d := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p i) bad
  apply avoid i hi
  have sub := Nat.dvd_sub d (Nat.dvd_mul_right (p i) ((l i*t)^2))
  simpa only [Nat.add_sub_cancel] using sub

end SunSynchronizedLift
