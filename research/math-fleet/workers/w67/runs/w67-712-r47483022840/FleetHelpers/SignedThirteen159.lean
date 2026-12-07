import Lean.Elab.Tactic.Omega

namespace W67.SignedThirteen159

theorem tight_deletion_exists_arithmetic (total : Int)
    (exact : total = 3 * 160) (noTight : 13 * 37 ≤ total) : False := by
  omega

theorem root_role_counts (a b c : Nat) (count : a + b + c = 13)
    (blank : 2*a + 3*b + 4*c = 38) (holes : a + 2*b + 4*c = 30) :
    a = 6 ∧ b = 2 ∧ c = 5 := by
  omega

theorem single_increment (extra : Nat) (incoming : 3*6 + 5 + extra = 24) :
    extra = 1 := by omega

theorem some_middle_is_tight (middleIncrement others : Nat)
    (total : middleIncrement + others = 1) : middleIncrement < 2 := by omega

theorem isolate_deletion (e h s hv : Int) (eh : e = 132) (hh : h = 8)
    (regular : s = 31) (isolated : hv = 0) :
    e - (s+hv) = 101 ∧ h - hv = 8 := by omega

theorem inherited_mark (d b k : Int) (nb : 0 ≤ b) (upper : b ≤ 2)
    (nk : 0 ≤ k)
    (identity : (d = 4 ∧ 2 = 3*b - 3 - k) ∨
                (d = 5 ∧ 2 = 3*b - 4 - k)) :
    b = 2 ∧ ((d = 4 ∧ k = 1) ∨ (d = 5 ∧ k = 0)) := by
  rcases identity with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem marked_parent (oldE oldH s h : Int)
    (ordinary : oldE = 132) (holes : oldH = 8)
    (regular : s = 31) (one : h = 1) :
    oldE - (s+h) = 100 ∧ oldH - h = 7 := by omega

theorem tight_successors_at_fourteen (loose tight deficit : Nat)
    (count : tight + loose = 14) (size : deficit = 14*159-11*202)
    (positive : loose ≤ deficit) : 10 ≤ tight := by omega

theorem too_few_four_sources (sources tight : Nat)
    (small : sources ≤ 2) (many : 10 ≤ tight)
    (incoming : tight ≤ 4*sources) : False := by omega

end W67.SignedThirteen159
