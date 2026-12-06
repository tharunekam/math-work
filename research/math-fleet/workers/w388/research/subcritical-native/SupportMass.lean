prelude
import Init.Data.List.Lemmas
import Init.Data.Nat.Dvd
import Init.Omega
import Init.RCases

/-! A finite lower bound on the reciprocal mass required of actual covering
rows. Clearing denominators makes the entire certificate integral. -/
namespace WheelSupportMass

abbrev Row := Nat × Nat

def hitRow (row : Row) (n : Nat) : Bool :=
  n % row.1 == row.2 % row.1

def hits (row : Row) (sites : List Nat) : Nat :=
  (sites.filter (hitRow row)).length

def totalHits (rows : List Row) (sites : List Nat) : Nat :=
  (rows.map (fun r => hits r sites)).sum

/-- Each covered occurrence contributes at least one to the sum of row counts. -/
theorem covered_count (rows : List Row) (sites : List Nat)
    (covers : ∀ n ∈ sites, ∃ r ∈ rows, hitRow r n = true) :
    sites.length ≤ totalHits rows sites := by
  induction sites with
  | nil => simp [totalHits, hits]
  | cons n sites ih =>
    have tail := ih (fun m h => covers m (by simp [h]))
    obtain ⟨r,hr,hit⟩ := covers n (by simp)
    have increase : totalHits rows sites + 1 ≤ totalHits rows (n :: sites) := by
      suffices h : ∀ rs : List Row, totalHits rs (n::sites) =
          totalHits rs sites + (rs.filter fun t => hitRow t n).length by
        rw [h]
        have member : r ∈ rows.filter (fun t => hitRow t n) := List.mem_filter.mpr ⟨hr,hit⟩
        have pos := List.length_pos_of_mem member
        omega
      intro rs
      induction rs with
      | nil => simp [totalHits]
      | cons r rs ih =>
        cases yes : hitRow r n <;>
          simp [totalHits, hits, List.filter, yes] at ih ⊢ <;> omega
    simp only [List.length_cons]
    omega

def numerator (rows : List Row) (Q : Nat) : Nat :=
  (rows.map (fun r => Q / r.1)).sum

/-- For a common denominator Q and any pointwise bound q·hits(q)≤K,
the actual reciprocal mass sum(1/q) is at least the covered stock divided by K. -/
theorem reciprocal_mass (rows : List Row) (sites : List Nat) (Q K : Nat)
    (covers : ∀ n ∈ sites, ∃ r ∈ rows, hitRow r n = true)
    (divides : ∀ r ∈ rows, r.1 ∣ Q)
    (cap : ∀ r ∈ rows, r.1 * hits r sites ≤ K) :
    Q * sites.length ≤ numerator rows Q * K := by
  have addCaps : Q * totalHits rows sites ≤ numerator rows Q * K := by
    clear covers
    induction rows with
    | nil => simp [totalHits,numerator]
    | cons r rs ih =>
      have t := ih (fun q h => divides q (by simp [h]))
        (fun q h => cap q (by simp [h]))
      have dq := divides r (by simp)
      have one : Q * hits r sites ≤ (Q / r.1) * K := by
        calc Q * hits r sites = ((Q/r.1)*r.1)*hits r sites :=
               by rw [Nat.div_mul_cancel dq]
             _ = (Q/r.1) * (r.1 * hits r sites) := Nat.mul_assoc _ _ _
             _ ≤ _ := Nat.mul_le_mul_left _ (cap r (by simp))
      simp only [totalHits,numerator,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul] at t ⊢
      exact Nat.add_le_add one t
  exact Nat.le_trans (Nat.mul_le_mul_left Q (covered_count rows sites covers)) addCaps

#print axioms covered_count
#print axioms reciprocal_mass
end WheelSupportMass
