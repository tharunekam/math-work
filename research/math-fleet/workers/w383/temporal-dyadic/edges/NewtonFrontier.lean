import Init

namespace Rule30NewtonEnvelope

def rowMax (a : Nat) : Nat → Nat
  | 0 => a
  | b+1 => max (rowMax a b) (a ||| (b+1))

def maxOr : Nat → Nat → Nat
  | 0,b => b
  | a+1,b => max (maxOr a b) (rowMax (a+1) b)

private theorem row_upper {a b c : Nat} (h : ∀n, n≤b → a ||| n≤c) :
    rowMax a b≤c := by
  induction b with
  | zero => simpa [rowMax] using h 0 (Nat.le_refl _)
  | succ b ih =>
    exact Nat.max_le.mpr ⟨ih (fun n hn=>h n (by omega)),h _ (Nat.le_refl _)⟩

private theorem row_point {a b n : Nat} (hn : n≤b) : a ||| n≤rowMax a b := by
  induction b with
  | zero =>
    have e : n=0 := by omega
    simp [e,rowMax]
  | succ b ih =>
    by_cases e : n=b+1
    · rw [e]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem max_upper {a b c : Nat} (h : ∀i, i≤a → ∀j, j≤b → i ||| j≤c) :
    maxOr a b≤c := by
  induction a with
  | zero => simpa [maxOr] using h 0 (Nat.le_refl _) b (Nat.le_refl _)
  | succ a ih =>
    exact Nat.max_le.mpr ⟨ih (fun i hi j hj=>h i (by omega) j hj),
      row_upper (h _ (Nat.le_refl _))⟩

theorem point_le {a b i j : Nat} (ha : i≤a) (hb : j≤b) : i ||| j≤maxOr a b := by
  induction a with
  | zero =>
    have e : i=0 := by omega
    simpa [e,maxOr] using hb
  | succ a ih =>
    by_cases e : i=a+1
    · subst i
      exact Nat.le_trans (row_point hb) (Nat.le_max_right _ _)
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem power_frontier {r b : Nat} (small : b<2^r) :
    maxOr (2^r) b=2^r+b := by
  apply Nat.le_antisymm
  · apply max_upper
    intro i hi j hj
    by_cases e : i=2^r
    · subst i
      rw [Nat.or_comm,Nat.or_two_pow_eq_add_of_lt (by omega : j<2^r)]
      omega
    · have cut:=Nat.or_lt_two_pow (by omega : i<2^r) (by omega : j<2^r)
      omega
  · have low:=point_le (Nat.le_refl (2^r)) (Nat.le_refl b)
    rw [Nat.or_comm,Nat.or_two_pow_eq_add_of_lt small] at low
    omega

theorem next_frontier {r a : Nat} (old : 2^r≤a) (limit : a<2^(r+1)) :
    maxOr a (2^r)=2^(r+1)-1 := by
  have pos : 0<2^r := Nat.two_pow_pos _
  have two : 2^(r+1)=2^r+2^r := by rw [Nat.pow_succ]; omega
  apply Nat.le_antisymm
  · apply max_upper
    intro i hi j hj
    have cap:=Nat.or_lt_two_pow (by omega : i<2^(r+1)) (by omega : j<2^(r+1))
    omega
  · have choose:=point_le (a:=a) (b:=2^r) (i:=2^r) (j:=2^r-1) old (by omega)
    rw [Nat.or_comm,Nat.or_two_pow_eq_add_of_lt (by omega : 2^r-1<2^r)] at choose
    omega

def envelope : Nat → Nat
  | 0 => 0
  | 1 => 1
  | j+2 => maxOr (envelope (j+1)) (envelope j)+1

/-- Exact one-step and ordinary two-step outcomes at every power frontier. -/
theorem frontier_step {j r : Nat} (now : envelope (j+1)=2^r)
    (prior : envelope j<2^r) :
    envelope (j+2)=2^r+envelope j+1 ∧
    (envelope j+1=2^r → envelope (j+2)=2^(r+1)) ∧
    (envelope j+1<2^r → envelope (j+3)=2^(r+1)) := by
  have step : envelope (j+2)=2^r+envelope j+1 := by
    change maxOr (envelope (j+1)) (envelope j)+1=_
    rw [now,power_frontier prior]
  have two : 2^(r+1)=2^r+2^r := by rw [Nat.pow_succ]; omega
  refine ⟨step,fun _=>by omega,?_⟩
  intro slack
  change maxOr (envelope (j+2)) (envelope (j+1))+1=_
  rw [now,next_frontier (r:=r) (by omega) (by omega)]
  omega

end Rule30NewtonEnvelope
#print axioms Rule30NewtonEnvelope.max_upper
#print axioms Rule30NewtonEnvelope.point_le
#print axioms Rule30NewtonEnvelope.power_frontier
#print axioms Rule30NewtonEnvelope.next_frontier
#print axioms Rule30NewtonEnvelope.frontier_step
