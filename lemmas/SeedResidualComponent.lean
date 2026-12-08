import SeedResidual2501
import SeedResidualWalk
import SeedSuffixCubicComponent

/-! Level-18 component deficits from the complete residual test through 2497. -/
namespace SeedResidualComponent

variable {rows : List (Nat × Nat)} {m : Nat}
variable (positive : 0<m)
variable (seed : ∀ v ∈ rows, 1<v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1%524288=1)
variable (form : ∀ v ∈ rows, ∃ c : Nat, v.1+1=2*c*53^v.2)
variable (factorization : 53^m+1=2*(rows.map Prod.fst).prod)

include seed form in
theorem row_bound {v : Nat × Nat} (h : v ∈ rows) : 5001*53^v.2 ≤ v.1 := by
  obtain ⟨c,eqn⟩ := form v h
  obtain ⟨large,dvd,res⟩ := seed v h
  have lower := SeedResidual2501.bound large dvd res eqn
  have pow : 0<53^v.2 := Nat.pow_pos (by decide)
  have mul := Nat.mul_le_mul_right (53^v.2) (show 5002≤2*c by omega)
  omega

include positive seed form factorization

/-- Lower bounds on the lost valuation for the two seed exponents. -/
theorem component :
    (m=262144 → (rows.map Prod.snd).sum+41 ≤ m) ∧
    (m=786432 → (rows.map Prod.snd).sum+43 ≤ m) ∧
    ((∀ p, (p,0) ∈ rows → 786432000000002 ≤ p) →
      m=786432 → (rows.map Prod.snd).sum+46 ≤ m) := by
  obtain ⟨p,marked,lower,residuals⟩ :=
    SeedSuffixCubicComponent.inputs positive seed form factorization
  have big := fun v hv => row_bound seed form (v := v) hv
  obtain ⟨_,run,budget,sum_le⟩ := SeedResidualWalk.from_rows factorization residuals big marked lower
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    have small := SeedResidualRecurrence.pure run budget
    omega
  · rintro rfl
    have small := SeedResidualRecurrence.triple run budget
    omega
  · intro stronger
    rintro rfl
    obtain ⟨_,run',budget',_⟩ := SeedResidualWalk.from_rows factorization residuals big marked (stronger p marked)
    have bound := SeedResidualRecurrence.triple_large run' budget'
    omega

/-- Even successor valuations strengthen the ordinary bounds to 42 and 44. -/
theorem even (parity : ∀ v ∈ rows, v.2%2=0) :
    (m=262144 → (rows.map Prod.snd).sum+42 ≤ m) ∧
    (m=786432 → (rows.map Prod.snd).sum+44 ≤ m) := by
  have ps : (rows.map Prod.snd).sum%2=0 := by
    clear positive seed form factorization
    induction rows with
    | nil => rfl
    | cons v vs ih =>
      have hd := parity v (List.mem_cons_self ..)
      have tl := ih (fun w hw => parity w (List.mem_cons_of_mem _ hw))
      simp only [List.map_cons, List.sum_cons]
      omega
  obtain ⟨a,b,_⟩ := component positive seed form factorization
  exact ⟨fun h => by have := a h; omega, fun h => by have := b h; omega⟩

/-- Transfer the three component bounds to an exact outside valuation balance. -/
theorem outside {O e : Nat} (le : m≤e) (balance : O+(rows.map Prod.snd).sum=e) :
    (m=262144 → e-m+41 ≤ O) ∧ (m=786432 → e-m+43 ≤ O) ∧
    ((∀ p, (p,0) ∈ rows → 786432000000002 ≤ p) → m=786432 → e-m+46 ≤ O) := by
  obtain ⟨a,b,c⟩ := component positive seed form factorization
  exact ⟨fun h => by have := a h; omega, fun h => by have := b h; omega,
    fun H h => by have := c H h; omega⟩

end SeedResidualComponent
