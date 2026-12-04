import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.SplitIfs

/-! Arithmetic bijection between the 1,152 standalone northwest tile ranks
    and whole-tile anchor/orientation coordinates. All ranks are zero-based.
    Rows0..14 have68 entries; rows15..16 have66, because their last two
    columns omit the orientation whose two arms both lie outside NW. -/
namespace Packing35.CornerSlotDecodeReview

abbrev Coordinates := Nat × Nat × Nat × Nat

def admissible (t : Coordinates) : Prop :=
  t.1 < 17 ∧ t.2.1 < 17 ∧ t.2.2.1 ≤ 1 ∧ t.2.2.2 ≤ 1 ∧
    (t.1+2*t.2.2.1 < 17 ∨ t.2.1+2*t.2.2.2 < 17)

def rank (t : Coordinates) : Nat :=
  if t.1 < 15 then 68*t.1+4*t.2.1+2*t.2.2.1+t.2.2.2
  else 1020+66*(t.1-15)+
    (if t.2.1 < 15 then 4*t.2.1+2*t.2.2.1+t.2.2.2
     else 60+3*(t.2.1-15)+2*t.2.2.1+t.2.2.2)

def decode (k : Nat) : Coordinates :=
  if k < 1020 then (k/68,(k%68)/4,(k%4)/2,k%2)
  else
    let row := 15+(k-1020)/66
    let u := (k-1020)%66
    if u < 60 then (row,u/4,(u%4)/2,u%2)
    else (row,15+(u-60)/3,((u-60)%3)/2,((u-60)%3)%2)

theorem rank_lt (t : Coordinates) (h : admissible t) : rank t < 1152 := by
  rcases t with ⟨r,c,a,b⟩
  simp only [admissible] at h
  simp only [rank]
  split_ifs <;> omega

theorem decode_rank (t : Coordinates) (h : admissible t) : decode (rank t) = t := by
  have finite :
      ∀ (r c : Fin 17) (a b : Fin 2),
        (r.val+2*a.val < 17 ∨ c.val+2*b.val < 17) →
          decode (rank (r.val,c.val,a.val,b.val)) = (r.val,c.val,a.val,b.val) := by
    decide +kernel
  rcases t with ⟨r,c,a,b⟩
  change r < 17 ∧ c < 17 ∧ a ≤ 1 ∧ b ≤ 1 ∧
    (r+2*a < 17 ∨ c+2*b < 17) at h
  exact finite ⟨r,h.1⟩ ⟨c,h.2.1⟩
    ⟨a,Nat.lt_succ_of_le h.2.2.1⟩ ⟨b,Nat.lt_succ_of_le h.2.2.2.1⟩ h.2.2.2.2

theorem decode_admissible (k : Nat) (h : k < 1152) : admissible (decode k) := by
  simp only [decode]
  split_ifs <;> simp only [admissible] <;> omega

theorem rank_decode (k : Nat) (h : k < 1152) : rank (decode k) = k := by
  simp only [decode]
  split_ifs <;> simp only [rank] <;> split_ifs <;> omega

theorem rank_injective {s t : Coordinates} (hs : admissible s) (ht : admissible t)
    (same : rank s = rank t) : s = t := by
  rw [← decode_rank s hs, ← decode_rank t ht, same]

theorem decode_injective {i j : Nat} (hi : i < 1152) (hj : j < 1152)
    (same : decode i = decode j) : i = j := by
  rw [← rank_decode i hi, ← rank_decode j hj, same]

#print axioms rank_lt
#print axioms decode_rank
#print axioms decode_admissible
#print axioms rank_decode
#print axioms rank_injective
#print axioms decode_injective
end Packing35.CornerSlotDecodeReview
