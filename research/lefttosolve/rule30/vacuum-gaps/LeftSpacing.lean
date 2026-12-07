import LeftClocks

namespace Rule30LeftClocks

def Recurrent (f : Nat → Bool) (v : Bool) := ∀T, ∃t, T≤t ∧ f t=v

theorem recurrent_of_new {f : Nat → Bool} {P : Nat}
    (hn : ∀T, ¬PeriodicFrom f T P) (v : Bool) : Recurrent f v := by
  intro T
  by_cases e : ∃t, T≤t ∧ f t=v
  · exact e
  apply False.elim (hn T ?_)
  intro t ht
  have a : f t≠v := fun eq => e ⟨t,ht,eq⟩
  have b : f (t+P)≠v := fun eq => e ⟨t+P,by omega,eq⟩
  cases v <;> cases h₁ : f t <;> cases h₂ : f (t+P) <;> simp_all

/-- A jump of the least joint period forces four consecutive columns to contain
black cells arbitrarily late. Any subsequent jump needs a white predecessor. -/
theorem after_jump {a b c d e f : Nat → Bool} {T P : Nat}
    (uc : Update a b c) (ud : Update b c d) (ue : Update c d e) (uf : Update d e f)
    (ha : PeriodicFrom a T P) (hb : PeriodicFrom b T P)
    (jump : ∀ t, ¬PeriodicFrom c t P) :
    (∀t, T≤t → b t=false) ∧
    Recurrent c true ∧ Recurrent d true ∧ Recurrent e true ∧ Recurrent f true := by
  have zero : ∀t, T≤t → b t=false := by
    intro t ht
    cases eq : b t
    · rfl
    · exact False.elim (jump (t+1) (reset uc ha hb ht eq))
  have cy := recurrent_of_new jump
  obtain ⟨r,hr,pulse⟩ := cy true T
  have one := latch ud zero hr pulse
  have dr : Recurrent d true := by
    intro t
    exact ⟨max t (r+1),Nat.le_max_left _ _,one _ (Nat.le_max_right _ _)⟩
  have er : ∀v, Recurrent e v := by
    intro v t
    obtain ⟨n,hn,bv⟩ := cy (!v) (max t (r+1))
    have e1 := ue n
    rw [bv,one n (by omega)] at e1
    refine ⟨n+1,by omega,?_⟩
    cases v <;> exact e1
  refine ⟨zero,cy true,dr,er true,?_⟩
  intro t
  by_cases yes : ∃n, t≤n ∧ f n=true
  · exact yes
  have z : ∀n, t≤n → f n=false := by
    intro n hn
    cases eq : f n
    · rfl
    · exact False.elim (yes ⟨n,hn,eq⟩)
  obtain ⟨n,hn,ev⟩ := er false (max t (r+1))
  have stateEq := uf n
  rw [one n (by omega),ev,z n (by omega),z (n+1) (by omega)] at stateEq
  contradiction

end Rule30LeftClocks
#print axioms Rule30LeftClocks.recurrent_of_new
#print axioms Rule30LeftClocks.after_jump
