import HornerTable

namespace Fleet687.Rosser.HornerBound

variable {ι : Type*}

def indices : List ℕ := (List.range 509).map (fun i => 3+i)
def highBands (ps : ℕ → List ι) : List (ChargedBand ι) :=
  indices.foldl (fun bs j => numericBand 1229 j (ps j) :: bs) []

private theorem fold_indices (xs : List ℕ) (t : Array Nat) :
    (xs.map (fun i => 3+i)).foldl (fun a j => Horner.band 1229 (2^25) j a) t =
      xs.foldl (fun a i => Horner.band 1229 (2^25) (3+i) a) t := by
  induction xs generalizing t with
  | nil => rfl
  | cons i is ih => exact ih _

private theorem opposite_boundary (g : Gate) (c : ι → ℕ) (v : ι → ℝ)
    (ps : List ι) (p : Bool) (s : ℕ) :
    boundary true g c v ps p s = boundary false g c v ps (!p) s := by
  induction ps generalizing p s with
  | nil => rfl
  | cons q rest ih => cases p <;> simp [boundary,ih]

/-- The two concrete stock-kernel outputs suffice to certify both normalized
Rosser errors for every genuine set of high-prime bands with these masses. -/
theorem two_numerical_bounds [DecidableEq ι] (ps : ℕ → List ι) (c : ι → ℕ) (v : ι → ℝ)
    (positive : ∀ p, 0≤v p ∧ v p<1)
    (valid : ∀ b ∈ highBands ps, ChargedBand.Valid false (levelGate 1229) c v b)
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    let all := (highBands ps).flatMap ChargedBand.primes
    boundary false (levelGate 1229) c v all false 0 / remaining v all ≤ (30358820:ℝ)/33554432 ∧
    boundary true (levelGate 1229) c v all false 0 / remaining v all ≤ (25214538:ℝ)/33554432 := by
  classical
  let base := Array.replicate 2460 0
  let table := Horner.run 1229 511 3 25
  have start : TableBound 1229 (2^25) base ([] : List (ChargedBand ι)) := by
    intro p s
    change (0:ℝ) ≤ (base[index 1229 p s]!:ℝ)/(2^25:ℕ)
    positivity
  have den (j : ℕ) (member : j∈indices) : 139<125*j := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    omega
  have generic := table_chain (D:=1229) (Q:=2^25) (by decide) ps indices den [] base start
  have compiled : TableBound 1229 (2^25) table (highBands ps) := by
    rw [show indices.foldl (fun a j => Horner.band 1229 (2^25) j a) base = table from
      fold_indices (List.range 509) base] at generic
    exact generic
  obtain ⟨_,real⟩ := ChargedBand.model_bounds false (levelGate 1229) c v positive (highBands ps) valid
  have lo : table[0]! = 30358820 := congrArg Prod.fst numbers
  have hi : table[1]! = 25214538 := congrArg Prod.snd numbers
  have first := (real false 0).trans (compiled false 0)
  have second := (real true 0).trans (compiled true 0)
  change _ ≤ (table[0]!:ℝ)/(2^25:ℕ) at first
  change _ ≤ (table[1]!:ℝ)/(2^25:ℕ) at second
  rw [lo] at first
  rw [hi] at second
  constructor
  · exact first
  · rw [opposite_boundary]
    exact second

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.two_numerical_bounds
