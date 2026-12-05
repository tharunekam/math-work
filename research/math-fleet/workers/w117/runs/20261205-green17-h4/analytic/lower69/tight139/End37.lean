import IntervalCounts

/-! Exact two-red configurations on a 37-cell end interval, proved from the original 17-term progression constraints. -/

namespace Green17End37
open Green17Prefix204 Green17Prefix138

def Hit (f : Nat → Bool) : Prop := ∀ u d : Nat, 0<d → u+16*d<37 →
  ∃ k : Nat, k<17 ∧ f (u+k*d)=true

def Sites (a b : Nat) : Prop := 3≤a ∧ a≤16 ∧ 20≤b ∧ b≤33 ∧ b≤a+17 ∧ a%2 ≠ b%2

theorem shape (f : Nat → Bool) (hit : Hit f) (cap : count f 0 37≤2) :
    ∃ a b : Nat, Sites a b ∧ ∀ i : Nat, i<37 → (f i=true ↔ i=a ∨ i=b) := by
  obtain ⟨a,ha,ared⟩ := hit 0 1 (by decide) (by decide)
  obtain ⟨j,hj,jred⟩ := hit 20 1 (by decide) (by decide)
  simp only [Nat.zero_add,Nat.mul_one] at ared
  simp only [Nat.mul_one] at jred
  let b := 20+j
  have hb : b<37 := by dsimp [b]; omega
  have bn : 20≤b := by dsimp [b]; omega
  have bred : f b=true := jred
  have support (i : Nat) (hi : i<37) : f i=true ↔ i=a ∨ i=b := by
    constructor
    · intro r
      by_cases x : i=a
      · exact Or.inl x
      by_cases y : i=b
      · exact Or.inr y
      have nd : [a,b,i].Nodup := by simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true]; omega
      have h := count_of_original_points f 0 37 [a,b,i] nd (by
        intro k hk
        simp only [List.mem_cons,List.mem_singleton] at hk
        rcases hk with e|e|e <;> subst k <;> first | exact ⟨Nat.zero_le _,ha,ared⟩ | exact ⟨Nat.zero_le _,hb,bred⟩ | exact ⟨Nat.zero_le _,hi,r⟩ | exact ⟨Nat.zero_le _,by omega,ared⟩)
      change 3≤count f 0 37 at h
      omega
    · intro either
      rcases either with e|e <;> subst i <;> assumption
  have covers (u d : Nat) (dp : 0<d) (fit : u+16*d<37) :
      ∃ k : Nat, k<17 ∧ (u+k*d=a ∨ u+k*d=b) := by
    obtain ⟨k,lt,red⟩ := hit u d dp fit
    have km := Nat.mul_le_mul_right d (show k≤16 by omega)
    exact ⟨k,lt,(support _ (by omega)).mp red⟩
  obtain ⟨u,hu,even⟩ := covers 0 2 (by decide) (by decide)
  obtain ⟨v,hv,odd⟩ := covers 1 2 (by decide) (by decide)
  have parity : a%2≠b%2 := by omega
  obtain ⟨w,hw,rightOdd⟩ := covers 3 2 (by decide) (by decide)
  obtain ⟨z,hz,rightEven⟩ := covers 4 2 (by decide) (by decide)
  have lower : 3≤a := by omega
  have upper : b≤33 := by omega
  obtain ⟨k,hk,gap⟩ := covers (a+1) 1 (by decide) (by omega)
  exact ⟨a,b,⟨lower,by omega,bn,upper,by omega,parity⟩,support⟩

theorem realize (a b : Nat) (h : Sites a b) : Hit (fun i => decide (i=a ∨ i=b)) := by
  obtain ⟨al,ah,bl,bh,gap,p⟩ := h
  intro u d dp fit
  have step : d=1 ∨ d=2 := by omega
  rcases step with e|e <;> subst d
  · by_cases small : u≤a
    · exact ⟨a-u,by omega,by apply decide_eq_true; left; omega⟩
    · exact ⟨b-u,by omega,by apply decide_eq_true; right; omega⟩
  · by_cases pa : a%2=u%2
    · exact ⟨(a-u)/2,by omega,by apply decide_eq_true; left; omega⟩
    · exact ⟨(b-u)/2,by omega,by apply decide_eq_true; right; omega⟩

def pairs : List (Nat × Nat) := (List.range 37).flatMap fun a =>
  ((List.range 37).filter fun b => decide (3≤a ∧ a≤16 ∧ 20≤b ∧ b≤33 ∧ b≤a+17 ∧ a%2≠b%2)).map fun b => (a,b)

theorem number_of_pairs : pairs.length=56 := by decide +kernel

#print axioms shape
#print axioms realize
#print axioms number_of_pairs
end Green17End37
