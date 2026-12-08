import SeedDyadicSearch
import SeedDyadicWalk
import SeedSuffixCubicComponent

/-!
# Even exponents in the triple level-18 component

Feasible positive exponents are even. For a coarse cap at most 512 we test
only half-exponents with the actual dyadic coefficient inequalities. Above
512 we use the largest even exponent within the cap.
-/
namespace SeedDyadicEven

open SeedDyadicSearch (Fits greatest greatest_dominates lossSharp)
open SeedSuffixRecurrence (loss)
open SeedDyadicCoefficients (rowC)

private def chosen (D0 t P r U cap : Nat) : Nat :=
  2 * (if 512 < cap then cap/2 else greatest (fun k => Fits D0 t P r U (2*k)) (cap/2))

private theorem dominated {D0 t P r U cap b : Nat} (even : b%2=0) (bound : b ≤ cap)
    (good : b ≤ 512 → Fits D0 t P r U b) : b ≤ chosen D0 t P r U cap := by
  unfold chosen
  split
  next _ => omega
  next small =>
    have eqn : 2*(b/2) = b := by omega
    have fit : Fits D0 t P r U (2*(b/2)) := by rw [eqn]; exact good (by omega)
    have h := greatest_dominates (fun k => Fits D0 t P r U (2*k))
        (Nat.div_le_div_right bound) fit
    omega

def advance (m D0 t P r U : Nat) : Nat :=
  U + chosen D0 t P r U (min (m/3) (U-loss r))

theorem row_sound {m D0 t P r U b : Nat} (even : b%2=0) (cap : b ≤ m/3)
    (coarse : b+loss r ≤ U) (sharp : b ≤ 512 → b+lossSharp r b ≤ U)
    (product : b ≤ 512 → 2*P*(2*rowC b-1)*2057^(t-1) ≤ 53^D0+1) :
    U+b ≤ advance m D0 t P r U :=
  Nat.add_le_add_left (dominated even (Nat.le_min.mpr ⟨cap, by omega⟩)
    (fun h => ⟨sharp h, product h⟩)) U

set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

/-- The capped even search stays strictly below the triple exponent for
all positive-row counts allowed by the scalar budget at deficit 42. -/
theorem finite_envelope : ∀ i : Fin 19,
    SeedDyadicWalk.iterate (advance 786432 42 i.val 34359738370) i.val 42 < 786432 := by
  decide +kernel

private theorem even_sum (xs : List (Nat × Nat)) (even : ∀ v ∈ xs, v.2 % 2 = 0) :
    (xs.map Prod.snd).sum % 2 = 0 := by
  induction xs with
  | nil => rfl
  | cons v rest ih =>
    have head := even v (List.mem_cons_self ..)
    have tail := ih (fun w hw => even w (List.mem_cons_of_mem v hw))
    simp only [List.map_cons, List.sum_cons]
    omega

/-- In the triple sector, the proven ordinary progression lower bound already
forces a deficit of 44 when every actual seed exponent is even. -/
theorem component {rows : List (Nat × Nat)}
    (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1)
    (form : ∀ v ∈ rows, ∃ c : Nat, v.1+1 = 2*c*53^v.2)
    (factorization : 53^786432+1 = 2*(rows.map Prod.fst).prod)
    (even : ∀ v ∈ rows, v.2 % 2 = 0) :
    (rows.map Prod.snd).sum + 44 ≤ 786432 := by
  obtain ⟨p, marked, lower, residuals⟩ :=
    SeedSuffixCubicComponent.inputs (m := 786432) (by decide) seed form factorization
  have parity := even_sum rows even
  by_cases done_ : (rows.map Prod.snd).sum + 44 ≤ 786432
  · exact done_
  · have deficit : 786432-(rows.map Prod.snd).sum ≤ 42 := by omega
    have row : ∀ v ∈ rows, v.1%524288=1 ∧ v.2%2=0 := fun v hv => ⟨(seed v hv).2.2, even v hv⟩
    obtain ⟨t, walk, budget, _⟩ := SeedDyadicWalk.from_rows
      (allowed := fun b => b%2=0) (sharp := lossSharp)
      (step := fun t => advance 786432 42 t 34359738370)
      factorization residuals marked lower row deficit deficit
      (fun r b _ _ => SeedDyadicSearch.lossSharp_le r b)
      (fun _ _ _ _ _ _ he hc coarse sharp prod => row_sound he hc coarse (fun _ => sharp) (fun _ => prod))
    have powD := Nat.pow_le_pow_right (by decide : 0 < 53) deficit
    have ht : t < 19 := by
      by_cases small : t < 19
      · exact small
      · have term := Nat.mul_le_mul_left (2*34359738370)
            (Nat.pow_le_pow_right (by decide : 0 < 2057) (show 19 ≤ t by omega))
        have limit : 53^42+1 < 2*34359738370*2057^19 := by decide +kernel
        omega
    exact False.elim (Nat.not_le_of_gt (finite_envelope ⟨t,ht⟩) walk)

/-- In the full balance `out + S = e`, the outside contribution exceeds the
difference between the full and component exponents by at least 44. -/
theorem outside {rows : List (Nat × Nat)} {e out : Nat}
    (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1)
    (form : ∀ v ∈ rows, ∃ c : Nat, v.1+1 = 2*c*53^v.2)
    (factorization : 53^786432+1 = 2*(rows.map Prod.fst).prod)
    (even : ∀ v ∈ rows, v.2 % 2 = 0) (included : 786432 ≤ e)
    (balance : out + (rows.map Prod.snd).sum = e) : e-786432+44 ≤ out := by
  have gap := component seed form factorization even
  omega

end SeedDyadicEven
