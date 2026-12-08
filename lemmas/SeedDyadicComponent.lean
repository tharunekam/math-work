import SeedDyadicWalk
import SeedDyadicSearch
import SeedSuffixCubicComponent

/-! Dyadic coefficient and cubic-cap bounds for the actual level-18 component. -/

namespace SeedDyadicComponent

private theorem iterate_eq (m D t P n u : Nat) :
    SeedDyadicWalk.iterate (SeedDyadicSearch.advance m D t P) n u =
      SeedDyadicSearch.run m D t P n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => exact ih _

/-- The actual row count obeys the residue-sensitive maximum recurrence,
including the distinguished zero row and each positive row's scalar cost. -/
theorem from_rows {rows : List (Nat × Nat)} {m p P : Nat}
    (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)
    (residuals : DonorBudget.LargeResiduals rows) (marked : (p,0) ∈ rows) (lower : P ≤ p)
    (residue : ∀ v ∈ rows, v.1%524288=1) :
    let D := m-(rows.map Prod.snd).sum
    ∃ t, m ≤ SeedDyadicSearch.run m D t P t D ∧
      2*P*2057^t ≤ 53^D+1 ∧ (rows.map Prod.snd).sum ≤ m := by
  let D := m-(rows.map Prod.snd).sum
  obtain ⟨t,walk,budget,sum_le⟩ := SeedDyadicWalk.from_rows
    (allowed := fun _ => True) (sharp := SeedDyadicSearch.lossSharp)
    (step := fun t => SeedDyadicSearch.advance m D t P)
    factorization residuals marked lower (fun v hv => ⟨residue v hv, trivial⟩)
    (Nat.le_refl D) (Nat.le_refl D)
    (fun r b _ _ => SeedDyadicSearch.lossSharp_le r b)
    (fun _ _ _ _ _ _ _ cap coarse sharp cost =>
      SeedDyadicSearch.row_sound cap coarse (fun _ => sharp) (fun _ => cost))
  exact ⟨t, (iterate_eq ..) ▸ walk, budget, sum_le⟩

section

variable {rows : List (Nat × Nat)} {m : Nat}
variable (positive : 0 < m)
variable (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1%524288=1)
variable (form : ∀ v ∈ rows, ∃ c : Nat, v.1+1=2*c*53^v.2)
variable (factorization : 53^m+1=2*(rows.map Prod.fst).prod)

include positive seed form factorization

/-- Deficits of the two concrete seed components without any primality or
distinctness assumptions on individual rows. -/
theorem component :
    (m=262144 → (rows.map Prod.snd).sum+39 ≤ m) ∧
    (m=786432 → (rows.map Prod.snd).sum+42 ≤ m) := by
  obtain ⟨p,marked,lower,residuals⟩ :=
    SeedSuffixCubicComponent.inputs positive seed form factorization
  obtain ⟨t,walk,budget,sum_le⟩ := from_rows factorization residuals marked lower
    (fun v hv => (seed v hv).2.2)
  constructor
  · intro hm
    have h := (SeedDyadicSearch.bounds (Or.inl hm) walk budget).1 hm
    omega
  · intro hm
    have h := (SeedDyadicSearch.bounds (Or.inr hm) walk budget).2 hm
    omega

/-- The larger, separately stipulated lower bound on the zero row sharpens
the pure and triple deficits to 41 and 43. -/
theorem component_large (large : ∀ p, (p,0) ∈ rows → 786432000000002 ≤ p) :
    (m=262144 → (rows.map Prod.snd).sum+41 ≤ m) ∧
    (m=786432 → (rows.map Prod.snd).sum+43 ≤ m) := by
  obtain ⟨p,marked,_,residuals⟩ :=
    SeedSuffixCubicComponent.inputs positive seed form factorization
  obtain ⟨t,walk,budget,sum_le⟩ := from_rows factorization residuals marked (large p marked)
    (fun v hv => (seed v hv).2.2)
  constructor
  · intro hm
    have h := (SeedDyadicSearch.bounds_large (Or.inl hm) walk budget).1 hm
    omega
  · intro hm
    have h := (SeedDyadicSearch.bounds_large (Or.inr hm) walk budget).2 hm
    omega

/-- Transfer all four deficits to the outside contribution in the exact
valuation balance. -/
theorem outside {e O : Nat} (component_le : m ≤ e) (balance : O+(rows.map Prod.snd).sum=e) :
    ((m=262144 → e-m+39 ≤ O) ∧ (m=786432 → e-m+42 ≤ O)) ∧
    ((∀ p, (p,0) ∈ rows → 786432000000002 ≤ p) →
      (m=262144 → e-m+41 ≤ O) ∧ (m=786432 → e-m+43 ≤ O)) := by
  obtain ⟨p,t⟩ := component positive seed form factorization
  constructor
  · exact ⟨fun h => by have := p h; omega, fun h => by have := t h; omega⟩
  · intro large
    obtain ⟨p',t'⟩ := component_large positive seed form factorization large
    exact ⟨fun h => by have := p' h; omega, fun h => by have := t' h; omega⟩

/-- Rounding the odd deficit bounds for even valuations. -/
theorem even_bounds (even : ∀ v ∈ rows, v.2%2=0) :
    (m=262144 → (rows.map Prod.snd).sum+40 ≤ m) ∧
    ((∀ p, (p,0) ∈ rows → 786432000000002 ≤ p) →
      (m=262144 → (rows.map Prod.snd).sum+42 ≤ m) ∧
      (m=786432 → (rows.map Prod.snd).sum+44 ≤ m)) := by
  have parity : (rows.map Prod.snd).sum%2=0 := by
    clear positive seed form factorization
    induction rows with
    | nil => rfl
    | cons v xs ih =>
      have h := even v (List.mem_cons_self ..)
      have t := ih (fun w hw => even w (List.mem_cons_of_mem _ hw))
      simp only [List.map_cons,List.sum_cons]
      omega
  obtain ⟨pure,_⟩ := component positive seed form factorization
  refine ⟨fun h => by have := pure h; omega, ?_⟩
  intro large
  obtain ⟨p,t⟩ := component_large positive seed form factorization large
  exact ⟨fun h => by have := p h; omega, fun h => by have := t h; omega⟩

end
end SeedDyadicComponent

