import lemmas.SunBaseNineRow
import lemmas.SunBaseNineCoverBudget
import lemmas.SunBaseNineForest
import lemmas.SunBaseNineSourceValuation

/-! The moving-row construction at the actual 43 sources of the finite
cover. Its terminal exponent is tied to the same cutoff as the coordinate
modulus estimate. -/
namespace SunBaseNine.MovingCover

open SunBaseNineCover CoverBudget
open SunBaseNineForest
open PrimitiveSelector.Truncation

private theorem moving (r : ActiveRow) : r.val.prime ≠ 11 := by
  have h := (List.mem_filter.mp r.property).2
  simpa [Budget.activeRows] using h

private noncomputable def initialUnit (r : ActiveRow) : Nat :=
  Classical.choose (source_valuation (listed r) (moving r))

private theorem initial_spec (r : ActiveRow) :
    r.val.prime.Coprime (initialUnit r) ∧
    9^r.val.period = 1+r.val.prime*initialUnit r :=
  Classical.choose_spec (source_valuation (listed r) (moving r))

private noncomputable def orderAt (r : ActiveRow) : Nat → Nat
  | 0 => r.val.period
  | j+1 => vertex r.val (listed r) j

private noncomputable def liftAt (r : ActiveRow) : Nat → Nat
  | 0 => 0
  | j+1 => level (edge_at r.val (listed r) j)

private noncomputable def unitAt (r : ActiveRow) : Nat → Nat
  | 0 => initialUnit r
  | j+1 => cofactor (edge_at r.val (listed r) j)

private theorem odd_unit {q : Nat} (hp : PrimitiveSelector.PrimeByDivisors q)
    (large : 7 ≤ q) : q.Coprime 9 := by
  have h : q.Coprime 3 := by
    rcases hp.2 (q.gcd 3) (Nat.gcd_dvd_left q 3) with one | full
    · exact one
    · have dv : q ∣ 3 := full ▸ Nat.gcd_dvd_right q 3
      have := Nat.le_of_dvd (by decide : 0<3) dv
      omega
  exact Nat.coprime_mul_iff_right.mpr ⟨h,h⟩

private theorem vertex_large (r : ActiveRow) (i : Nat) : 7 ≤ vertex r.val (listed r) i := by
  have finite : ∀ row ∈ rows, 7 ≤ row.prime := by decide
  exact Nat.le_trans (finite _ (listed r)) (seed_le (seed r.val (listed r)) i)

noncomputable def parameters (r : ActiveRow) : RowParameters where
  vertex := vertex r.val (listed r)
  period := orderAt r
  level := liftAt r
  cofactor := unitAt r
  modulus := exponentModulus r.val (listed r)
  prime := vertex_prime r.val (listed r)
  inert i := (chain (seed r.val (listed r)) i).property.2
  large i := Nat.le_trans (by decide) (vertex_large r i)
  unitNine i := odd_unit (vertex_prime _ (listed r) i) (vertex_large r i)
  unitCofactor i := by
    cases i with
    | zero => exact (initial_spec r).1
    | succ j => exact (valuation_spec (edge_at r.val (listed r) j)).1
  unitModulus := current_coprime r.val (listed r)
  base i := by
    cases i with
    | zero => simpa only [orderAt,liftAt,unitAt,root_vertex,Nat.mul_zero,Nat.zero_add,Nat.pow_one] using (initial_spec r).2
    | succ j => exact (valuation_spec (edge_at r.val (listed r) j)).2.1
  divides i := by
    cases i with
    | zero => exact Nat.dvd_refl _
    | succ j => exact predecessor_divides r.val (listed r) j
  positive := (source_data _ (listed r)).1
  update _ := rfl
  nextOrder i := (edge_at r.val (listed r) i).order

theorem modulus_product (r : ActiveRow) (j : Nat) :
    (parameters r).modulus (j+1)=r.val.period*primeProduct (rowChain r).vertex j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [(parameters r).update,ih]
    change (_*_)*_=_*(_*_)
    exact Nat.mul_assoc .. 

noncomputable def residue (r : ActiveRow) (i : Nat) :=
  anchor (parameters r) 62500 (1+3125^2) r.val.residue i

noncomputable def modulus (r : ActiveRow) (i : Nat) :=
  (parameters r).vertex i ^ (2*(parameters r).level i+2)

noncomputable def target (r : ActiveRow) (i : Nat) := 62500+9^(residue r (i+1))

theorem target_unit (r : ActiveRow) (i : Nat) :
    target r i % (parameters r).vertex i ≠ (1+3125^2) % (parameters r).vertex i :=
  local_target_unit (parameters r) 62500 (1+3125^2) r.val.residue i (source_target_ne (listed r))

theorem active_excludes (r : ActiveRow) (E n b x y : Nat)
    (stop : Budget.Stops (rowChain r) E (Budget.cutoff (rowChain r) E))
    (row : b%r.val.period=r.val.residue) (repr : n=62500+9^b+x^2+y^2)
    (targets : ∀ i, i<Budget.cutoff (rowChain r) E+2 →
      n%modulus r i=target r i%modulus r i) : E < b := by
  apply row_excludes (parameters r) 62500 (1+3125^2) r.val.residue n b x y
    (Budget.cutoff (rowChain r) E+1) E (source_data _ (listed r)).2.2.1 row repr targets
  rw [modulus_product]
  exact stop.2

/-- The stationary row at 11 and all 43 moving rows together eliminate
every size-feasible exponent in the remaining second-root-250 channel. -/
theorem cover_excludes (E n : Nat) (small : n < 9^E)
    (stops : ∀ r : ActiveRow, Budget.Stops (rowChain r) E (Budget.cutoff (rowChain r) E))
    (stationary : n%121=(62500+9^4+11)%121)
    (targets : ∀ (r : ActiveRow) i, i<Budget.cutoff (rowChain r) E+2 →
      n%modulus r i=target r i%modulus r i) :
    ¬ ∃ b x y : Nat, n=62500+9^b+x^2+y^2 := by
  rintro ⟨b,x,y,h⟩
  obtain ⟨r,hr,hb⟩ := covers b
  by_cases ex : r.prime=11
  · obtain ⟨hm,ha⟩ := stationary_source hr ex
    rw [hm,ha] at hb
    exact elevenSource hb stationary x y h
  · have mem : r ∈ Budget.activeRows := List.mem_filter.mpr ⟨hr,by simpa using ex⟩
    let R : ActiveRow := ⟨r,mem⟩
    have tooLarge := active_excludes R E n b x y (stops R) hb h (targets R)
    have pw := Nat.pow_le_pow_right (by decide : 0<9) (Nat.le_of_lt tooLarge)
    omega

#print axioms parameters
#print axioms modulus_product
#print axioms target_unit
#print axioms active_excludes
#print axioms cover_excludes
end SunBaseNine.MovingCover
