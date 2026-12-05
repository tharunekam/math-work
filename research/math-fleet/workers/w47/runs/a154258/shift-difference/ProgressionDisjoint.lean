import LeastGap98
import Progression33655

namespace A154258.Progression33655

open A154258.ShiftDifference

private theorem pair_eq (n : Nat) : GapRectangle98.pair n = (Nat.fib n,Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GapRectangle98.pair,ih]
    change (Nat.fib (n+1),Nat.fib n+Nat.fib (n+1)) = (Nat.fib (n+1),Nat.fib (n+2))
    rw [Nat.fib_add_two]

private theorem eligibility (s t : Nat) : GapRectangle98.eligible s t ↔ Eligible s t := by
  simp only [GapRectangle98.eligible,Eligible,pair_eq,Nat.odd_iff]

private theorem value_eq (s t : Nat) : GapRectangle98.value s t = shift s t := by
  simp only [GapRectangle98.value,pair_eq,shift]

private theorem rectangle_lower {d s t b u : Nat} (positive : 0<d) (div : d%step=0)
    (h : InRect 52 s t) (j : InRect 52 b u) (eq : shift s t+d=shift b u) : lower≤d := by
  let x := GapRectangle98.value s t
  let y := GapRectangle98.value b u
  have xy : x+d=y := by simpa only [x,y,value_eq] using eq
  have mod : x%step=y%step := by rw [←xy,Nat.add_mod,div,Nat.add_zero,Nat.mod_mod]
  have small := minimum_in_rectangle h.2.1 h.2.2 j.2.1 j.2.2
    ((eligibility _ _).mpr h.1) ((eligibility _ _).mpr j.1) mod
    (show x<y by omega)
  change x+lower≤y at small
  omega

theorem lower_if_attained {d : Nat} (positive : 0<d) (div : d%step=0) (att : Attained d) :
    lower≤d := by
  by_contra! small
  obtain ⟨s,t,b,u,hs,hb,g⟩ := att
  have cut : 5195255039<Nat.fib (52-3) := by
    have h : 5195255039<(GapRectangle98.pair (52-3)).1 := by decide
    simpa only [pair_eq] using h
  obtain ⟨x,y,z,w,hx,hz,gap⟩ :=
    finite_reduction 52 5195255039 d s t b u (by decide) cut positive (by omega) hs hb g
  rcases gap with eq|eq
  · exact (Nat.not_le_of_lt small) (rectangle_lower positive div hx hz eq)
  · exact (Nat.not_le_of_lt small) (rectangle_lower positive div hz hx eq)

theorem endpoint : Attained lower := by
  have h : GapRectangle98.eligible 43 9 := by unfold GapRectangle98.eligible; decide
  have j : GapRectangle98.eligible 6 25 := by unfold GapRectangle98.eligible; decide
  have eq : GapRectangle98.value 43 9+lower=GapRectangle98.value 6 25 := by decide
  exact ⟨43,9,6,25,(eligibility _ _).mp h,(eligibility _ _).mp j,Or.inl (by simpa only [value_eq] using eq)⟩

theorem least_attained_multiple : IsLeast {d : Nat | 0<d ∧ d%step=0 ∧ Attained d} lower := by
  refine ⟨⟨by decide,by decide,endpoint⟩,?_⟩
  intro d h
  exact lower_if_attained h.1 h.2.1 h.2.2

/-- No two input positions among 154368 translates can have the same additive summand p. -/
theorem no_shared_summand_154368 {n p i j s t b u : Nat} (ij : i<j) (cap : j<154368)
    (hs : Eligible s t) (hb : Eligible b u)
    (one : p+shift s t=n+i*step) (two : p+shift b u=n+j*step) : False := by
  let k := j-i
  have kp : 0<k := by dsimp [k]; omega
  have kl : k<154368 := by dsimp [k]; omega
  have plus : i+k=j := by dsimp [k]; omega
  have mul : i*step+k*step=j*step := by rw [←Nat.add_mul,plus]
  have att : Attained (k*step) := ⟨s,t,b,u,hs,hb,Or.inl (by omega)⟩
  have h := lower_if_attained (d:=k*step) (Nat.mul_pos kp (by decide)) (by simp) att
  change 5195255040≤k*33655 at h
  omega

#print axioms least_attained_multiple
#print axioms no_shared_summand_154368
end A154258.Progression33655
