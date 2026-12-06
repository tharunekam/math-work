import Init

/-! Positional products with a fixed sum. Each movable block contributes one
independent binary choice. The two complementary words have a common sum,
even when adding two local digits creates a carry. -/
namespace Erdos28.Blocks

inductive Box where
  | unit
  | fixed (digit : Nat) (higher : Box)
  | fork (left right : Nat) (higher : Box)
deriving Repr

def Valid (B : Nat) : Box → Prop
  | .unit => True
  | .fixed d q => d < B ∧ Valid B q
  | .fork a b q => a < B ∧ b < B ∧ a ≠ b ∧ Valid B q

def Contains (B : Nat) : Box → Nat → Prop
  | .unit, x => x = 0
  | .fixed d q, x => ∃ y, Contains B q y ∧ x = d + B*y
  | .fork a b q, x => ∃ y, Contains B q y ∧ (x = a + B*y ∨ x = b + B*y)

def forks : Box → Nat
  | .unit => 0
  | .fixed _ q => forks q
  | .fork _ _ q => forks q + 1

def target (B : Nat) : Box → Nat
  | .unit => 0
  | .fixed d q => (d+d) + B*target B q
  | .fork a b q => (a+b) + B*target B q

/-- A direct injection into the ordered representations of a single integer.
The quantified predicate A can be any superset of this positional box. -/
theorem many (B : Nat) (hB : 0 < B) (q : Box) (hq : Valid B q) :
    ∃ f g : Nat → Nat,
      (∀ i, i < 2 ^ forks q →
        Contains B q (f i) ∧ Contains B q (g i) ∧ f i + g i = target B q) ∧
      (∀ i j, i < 2 ^ forks q → j < 2 ^ forks q → f i = f j → i = j) := by
  induction q with
  | unit =>
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro i hi
      exact ⟨rfl, rfl, rfl⟩
    · simp [forks]
  | fixed d q ih =>
    obtain ⟨f,g,h,inj⟩ := ih hq.2
    refine ⟨fun i => d+B*f i, fun i => d+B*g i, ?_, ?_⟩
    · intro i hi
      obtain ⟨hf,hg,hs⟩ := h i hi
      exact ⟨⟨f i,hf,rfl⟩, ⟨g i,hg,rfl⟩, by
        simp only [target, ← hs, Nat.mul_add]
        omega⟩
    · intro i j hi hj he
      apply inj i j hi hj
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel he)
  | fork a b q ih =>
    obtain ⟨ha,hb,hab,hq'⟩ := hq
    obtain ⟨f,g,h,inj⟩ := ih hq'
    let m := 2 ^ forks q
    let u := fun i => if i < m then a + B*f i else b + B*f (i-m)
    let v := fun i => if i < m then b + B*g i else a + B*g (i-m)
    have twice : 2 ^ forks (.fork a b q) = m+m := by simp [forks, Nat.pow_succ, m, Nat.mul_two]
    refine ⟨u,v,?_,?_⟩
    · intro i hi
      rw [twice] at hi
      by_cases hsmall : i < m
      · obtain ⟨hf,hg,hs⟩ := h i hsmall
        simp only [u,v,if_pos hsmall]
        exact ⟨⟨f i,hf,Or.inl rfl⟩, ⟨g i,hg,Or.inr rfl⟩, by
          simp only [target, ← hs, Nat.mul_add]
          omega⟩
      · have hsub : i - m < m := by omega
        obtain ⟨hf,hg,hs⟩ := h (i-m) hsub
        simp only [u,v,if_neg hsmall]
        exact ⟨⟨f (i-m),hf,Or.inr rfl⟩, ⟨g (i-m),hg,Or.inl rfl⟩, by
          simp only [target, ← hs, Nat.mul_add]
          omega⟩
    · intro i j hi hj he
      rw [twice] at hi hj
      by_cases si : i < m <;> by_cases sj : j < m
      · simp only [u,if_pos si,if_pos sj] at he
        exact inj i j si sj (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel he))
      · simp only [u,if_pos si,if_neg sj] at he
        have hol := congrArg (fun n => n % B) he
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hol
        exact (hab hol).elim
      · simp only [u,if_neg si,if_pos sj] at he
        have hol := congrArg (fun n => n % B) he
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hol
        exact (hab hol.symm).elim
      · simp only [u,if_neg si,if_neg sj] at he
        have hsub := inj (i-m) (j-m) (by omega) (by omega)
          (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel he))
        omega

#print axioms many
end Erdos28.Blocks
