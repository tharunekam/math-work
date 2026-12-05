import Std

namespace EricksonInterior

/-- The points of a half-open interval all occur in the list of exceptional cases. -/
def pointsCover (points : List Nat) (first stop : Nat) : Bool :=
  (List.range (stop-first)).all fun i => decide (first+i ∈ points)

private theorem point_listed {points : List Nat} {first stop c : Nat}
    (checked : pointsCover points first stop = true) (low : first ≤ c)
    (high : c < stop) : c ∈ points := by
  have idx : c-first ∈ List.range (stop-first) := List.mem_range.mpr (by omega)
  have hit : first + (c-first) ∈ points :=
    of_decide_eq_true (List.all_eq_true.mp checked (c-first) idx)
  rwa [show first+(c-first)=c by omega] at hit

/-- Scan the triangle intervals. All gaps between them must be present in the
explicit exceptional list, including the gaps before and after the intervals. -/
def checkCover (points : List Nat) (stop first : Nat) : List (Nat × Nat) → Bool
  | [] => pointsCover points first (stop+1)
  | x :: xs => pointsCover points first x.1 && checkCover points stop (x.2+1) xs

theorem cover_sound {points : List Nat} {first stop c : Nat} {spans : List (Nat × Nat)}
    (checked : checkCover points stop first spans = true) (low : first ≤ c)
    (high : c ≤ stop) :
    (∃ v ∈ spans, v.1 ≤ c ∧ c ≤ v.2) ∨ c ∈ points := by
  induction spans generalizing first with
  | nil => exact Or.inr (point_listed checked low (by omega))
  | cons r rs ih =>
    obtain ⟨before,after⟩ := Bool.and_eq_true_iff.mp checked
    by_cases left : c < r.1
    · exact Or.inr (point_listed before low left)
    by_cases right : c ≤ r.2
    · exact Or.inl ⟨r,List.mem_cons_self,by omega,right⟩
    rcases ih after (by omega) with ⟨v,hv,lo,hi⟩ | hp
    · exact Or.inl ⟨v,List.mem_cons_of_mem r hv,lo,hi⟩
    · exact Or.inr hp

end EricksonInterior
