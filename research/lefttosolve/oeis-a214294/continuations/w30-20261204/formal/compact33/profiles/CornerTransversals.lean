import Mathlib

set_option maxHeartbeats 150000

namespace CapDP.CornerTransversals

/-- Coordinates in the 14-square use the injective local code 16*r+c. -/
def clause : Nat → List Nat
  | 0 => [0,3,35]
  | 1 => [0,3,48]
  | 2 => [0,35,50]
  | 3 => [0,48,50]
  | 4 => [2,3,32,35]
  | 5 => [2,3,32,48]
  | 6 => [2,32,35,50]
  | 7 => [2,32,48,50]
  | _ => []

def meets (H : Finset Nat) (k : Nat) : Bool := (clause k).any (fun v => decide (v∈H))

def listed (H : Finset Nat) : Prop :=
  H={0,2} ∨ H={0,32} ∨ H={3,50} ∨ H={35,48}

/-- The eight transversals are the Boolean dual of the four possible pairs. -/
theorem bool_dual : ∀ a b c d e f g : Bool,
    ((a || (d || f)) && ((a || (d || g)) && ((a || (f || e)) && ((a || (g || e)) &&
      ((b || (d || (c || f))) && ((b || (d || (c || g))) &&
      ((b || (c || (f || e))) && (b || (c || (g || e)))))))))) =
      ((a && b) || ((a && c) || ((d && e) || (f && g)))) := by decide +kernel

theorem meets_iff (H : Finset Nat) (k : Nat) :
    meets H k = true ↔ ∃ v∈clause k, v∈H := by simp [meets]

private theorem eq_pair (H : Finset Nat) (bound : H.card≤2) (a b : Nat)
    (diff : a≠b) (ha : a∈H) (hb : b∈H) : H={a,b} := by
  have sub : ({a,b} : Finset Nat)⊆H := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have sz : ({a,b} : Finset Nat).card=2 := by simp [diff]
  exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm

/-- H is the whole hole set, including any cells outside the seven named positions. -/
theorem whole_set (H : Finset Nat) (bound : H.card≤2)
    (hit : ∀ k : Fin 8, meets H k=true) : listed H := by
  have h0 : meets H (0 : Nat)=true := hit (0 : Fin 8)
  have h1 : meets H (1 : Nat)=true := hit (1 : Fin 8)
  have h2 : meets H (2 : Nat)=true := hit (2 : Fin 8)
  have h3 : meets H (3 : Nat)=true := hit (3 : Fin 8)
  have h4 : meets H (4 : Nat)=true := hit (4 : Fin 8)
  have h5 : meets H (5 : Nat)=true := hit (5 : Fin 8)
  have h6 : meets H (6 : Nat)=true := hit (6 : Fin 8)
  have h7 : meets H (7 : Nat)=true := hit (7 : Fin 8)
  simp only [meets,clause,List.any_cons,List.any_nil,Bool.or_false] at h0 h1 h2 h3 h4 h5 h6 h7
  have dual := bool_dual (decide (0∈H)) (decide (2∈H)) (decide (32∈H)) (decide (3∈H)) (decide (50∈H)) (decide (35∈H)) (decide (48∈H))
  rw [h0,h1,h2,h3,h4,h5,h6,h7] at dual
  have pair := dual.symm
  change (((decide (0∈H))&&(decide (2∈H)))||(((decide (0∈H))&&(decide (32∈H)))||(((decide (3∈H))&&(decide (50∈H)))||((decide (35∈H))&&(decide (48∈H))))))=true at pair
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pair
  rcases pair with p | p | p | p
  · exact Or.inl (eq_pair H bound 0 2 (by decide) p.1 p.2)
  · exact Or.inr (Or.inl (eq_pair H bound 0 32 (by decide) p.1 p.2))
  · exact Or.inr (Or.inr (Or.inl (eq_pair H bound 3 50 (by decide) p.1 p.2)))
  · exact Or.inr (Or.inr (Or.inr (eq_pair H bound 35 48 (by decide) p.1 p.2)))

end CapDP.CornerTransversals
