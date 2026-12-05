prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.Nat.Div.Lemmas
import Init.Omega

namespace Fleet687.LatePrime

/-- The integer excess above a threshold. -/
def excess (k t : Nat) := k - t

/-- The sum over all q lifts of a single old phase with k units. -/
def lifted (q k t : Nat) : Nat :=
  (q - k) * excess k t + k * excess (k - 1) t

theorem lifted_eq (q k t : Nat) (hk : k ≤ q) (ht : t < q) :
    lifted q k t = (q - (t + 1)) * excess k t + t * excess k (t + 1) := by
  unfold lifted excess
  by_cases h : k ≤ t
  · have h₁ : k - t = 0 := by omega
    have h₂ : k - 1 - t = 0 := by omega
    have h₃ : k - (t + 1) = 0 := by omega
    simp [h₁, h₂, h₃]
  · let r := k - (t + 1)
    let s := q - k
    have h₁ : k - t = r + 1 := by dsimp [r]; omega
    have h₂ : k - 1 - t = r := by dsimp [r]; omega
    have h₃ : q - (t + 1) = s + r := by dsimp [s, r]; omega
    have h₄ : k = t + 1 + r := by dsimp [r]; omega
    change s * (k - t) + k * (k - 1 - t) = (q - (t + 1)) * (k - t) + t * r
    rw [h₁, h₂, h₃, h₄]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

/-- A histogram records the unit count and its number of old phases. -/
abbrev Histogram := List (Nat × Nat)

def total (bins : Histogram) (f : Nat → Nat) : Nat :=
  match bins with
  | [] => 0
  | (k, n) :: tail => n * f k + total tail f

theorem lift_total (q t : Nat) (bins : Histogram) (ht : t < q)
    (bounded : ∀ item ∈ bins, item.1 ≤ q) :
    total bins (fun k => lifted q k t) =
      (q - (t + 1)) * total bins (fun k => excess k t) +
      t * total bins (fun k => excess k (t + 1)) := by
  induction bins with
  | nil => simp [total]
  | cons item tail ih =>
    obtain ⟨k, n⟩ := item
    have hk := bounded (k, n) (List.mem_cons_self ..)
    have rest := ih (fun z hz => bounded z (List.mem_cons_of_mem _ hz))
    simp only [total, lifted_eq q k t hk ht, rest, Nat.mul_add]
    simp only [Nat.mul_left_comm, Nat.add_assoc, Nat.add_left_comm]

/-- The factor scale converts the old counts to the same denominator. -/
theorem lift_preserves_comparison (q t scale : Nat) (old next : Histogram)
    (ht : t < q) (ho : ∀ z ∈ old, z.1 ≤ q) (hn : ∀ z ∈ next, z.1 ≤ q)
    (here : scale * total old (fun k => excess k t) ≤ total next (fun k => excess k t))
    (above : scale * total old (fun k => excess k (t + 1)) ≤ total next (fun k => excess k (t + 1))) :
    scale * total old (fun k => lifted q k t) ≤ total next (fun k => lifted q k t) := by
  rw [lift_total _ _ _ ht ho, lift_total _ _ _ ht hn, Nat.mul_add]
  have a := Nat.mul_le_mul_left (q - (t + 1)) here
  have b := Nat.mul_le_mul_left t above
  simpa only [Nat.mul_left_comm scale] using Nat.add_le_add a b

end Fleet687.LatePrime

#print axioms Fleet687.LatePrime.lifted_eq
#print axioms Fleet687.LatePrime.lift_total
#print axioms Fleet687.LatePrime.lift_preserves_comparison
