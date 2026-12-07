import Std.Tactic
namespace SeventeenScore908

def forks : Nat → Nat
  | 0 => 0
  | d + 1 => forks d + d

theorem tangent (d : Nat) : 5*d ≤ forks d + 15 := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [forks, Nat.mul_succ]
    by_cases hd : 5 ≤ d
    · omega
    · have small : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
      rcases small with h | h | h | h | h <;> subst d <;> decide

theorem tangent_sum (ds : List Nat) :
    5*ds.sum ≤ (ds.map forks).sum + 15*ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd := tangent d
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.mul_succ, Nat.mul_add]
    omega

theorem support (ds : List Nat) (E H : Nat) (hn : ds.length=17)
    (partition : E+H+(ds.map forks).sum=680) (signed : E≤377+H) :
    2*E+5*ds.sum ≤ 1312 := by
  have ht := tangent_sum ds
  omega

theorem score (ds : List Nat) (E H : Nat) (hn : ds.length=17)
    (partition : E+H+(ds.map forks).sum=680) (signed : E≤377+H)
    (ordinary : E≤405) (top : E=405 → ds.sum≤96) :
    2*E+ds.sum ≤ 908 ∧ (2*E+ds.sum=908 → E=404 ∧ ds.sum=100) := by
  have bound := support ds E H hn partition signed
  by_cases h : E=405
  · have ht := top h
    omega
  · omega

theorem other_supports (E A : Nat) (signed : 2*E+5*A≤1312)
    (ordinary : E≤405) (top : E=405 → A≤96) :
    E+A≤504 ∧ E+2*A≤605 := by
  by_cases h : E=405
  · have ht := top h
    omega
  · omega

theorem excludes_335 (p h k e b : Int)
    (localBound : 2*(p+h)+3*e ≤ 122+k+9*b)
    (hn : 0≤h) (he : 0≤e) (hk : k≤4) (hb : b≤1) : p<69 := by omega

end SeventeenScore908
