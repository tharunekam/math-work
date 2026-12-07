module
prelude
public import Init.RCases
public import Init.ByCases
public import Init.Omega

@[expose] public section

namespace W868.CayleyRootBalance

universe u
variable {V : Type u} [DecidableEq V]

def hit (p x : V) : Nat := if p = x then 1 else 0

def count (p x y z : V) : Nat := hit p x + hit p y + hit p z

/-- The three directed differences ab, cd, ef sum to zero coordinatewise in Z/m. -/
def balanced (m : Nat) (a b c d e f : V) : Prop :=
  ∀ p, count p a c e % m = count p b d f % m

def directedCycle (a b c d e f : V) : Prop :=
  (a = d ∧ c = f ∧ e = b) ∨ (a = f ∧ c = b ∧ e = d)

private theorem hit_bound (p x : V) : hit p x ≤ 1 := by
  unfold hit
  split <;> decide

private theorem count_bound (p x y z : V) : count p x y z ≤ 3 := by
  have xh := hit_bound p x
  have yh := hit_bound p y
  have zh := hit_bound p z
  unfold count
  omega

private theorem proper_count (x y z : V) (distinct : ¬ (x = y ∧ y = z)) (p : V) :
    count p x y z < 3 := by
  by_cases px : p = x <;> by_cases py : p = y <;> by_cases pz : p = z <;>
    simp_all [count,hit]

private theorem pairs {a b c d : V} (h : ∀ p, hit p a + hit p b = hit p c + hit p d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases ac : a = c
  · subst c
    have hb := h b
    have eq : hit b b = hit b d := by omega
    by_cases bd : b = d
    · exact Or.inl ⟨rfl,bd⟩
    · simp [hit,bd] at eq
  · have ha := h a
    by_cases ad : a = d
    · subst d
      have hb := h b
      have eq : hit b b = hit b c := by omega
      by_cases bc : b = c
      · exact Or.inr ⟨rfl,bc⟩
      · simp [hit,bc] at eq
    · simp [hit,ac,ad] at ha
      omega

private theorem ordinary {a b c d e f : V} (ab : a ≠ b) (_cd : c ≠ d) (ef : e ≠ f)
    (h : ∀ p, count p a c e = count p b d f) : directedCycle a b c d e f := by
  by_cases ad : a = d
  · subst d
    have pair := pairs (a := c) (b := e) (c := b) (d := f) (by
      intro p
      have hp := h p
      unfold count at hp
      omega)
    rcases pair with ⟨_,eq⟩ | ⟨cf,eb⟩
    · exact False.elim (ef eq)
    · exact Or.inl ⟨rfl,cf,eb⟩
  · have ha := h a
    have af : a = f := by
      apply Classical.byContradiction
      intro notaf
      simp [count,hit,ab,ad,notaf] at ha
      omega
    subst f
    have pair := pairs (a := c) (b := e) (c := b) (d := d) (by
      intro p
      have hp := h p
      unfold count at hp
      omega)
    rcases pair with ⟨cb,ed⟩ | ⟨cd,_⟩
    · exact Or.inr ⟨rfl,cb,ed⟩
    · exact False.elim (_cd cd)

theorem balanced_large {m : Nat} (hm : 4 ≤ m) {a b c d e f : V}
    (ab : a ≠ b) (cd : c ≠ d) (ef : e ≠ f) (h : balanced m a b c d e f) :
    directedCycle a b c d e f := by
  apply ordinary ab cd ef
  intro p
  have ha : count p a c e < m := Nat.lt_of_le_of_lt (count_bound p a c e) (by omega)
  have hb : count p b d f < m := Nat.lt_of_le_of_lt (count_bound p b d f) (by omega)
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using h p

private theorem same_tail {a b c d e f : V}
    (ab : a ≠ b) (same : a = c ∧ c = e) (h : balanced 3 a b c d e f) :
    b = d ∧ d = f := by
  obtain ⟨ac,ce⟩ := same
  subst e
  subst c
  have hb := h b
  have ba : b ≠ a := Ne.symm ab
  by_cases bd : b = d <;> by_cases bf : b = f <;> simp_all [count,hit]

theorem balanced_three {a b c d e f : V}
    (ab : a ≠ b) (cd : c ≠ d) (ef : e ≠ f) (h : balanced 3 a b c d e f) :
    directedCycle a b c d e f ∨ (a = c ∧ c = e ∧ b = d ∧ d = f) := by
  by_cases ph : a = c ∧ c = e
  · exact Or.inr ⟨ph.1, ph.2, same_tail ab ph h⟩
  · have pt : ¬ (b = d ∧ d = f) := by
      intro same
      exact ph (same_tail (Ne.symm ab) same (fun p => (h p).symm))
    apply Or.inl
    apply ordinary ab cd ef
    intro p
    simpa only [Nat.mod_eq_of_lt (proper_count a c e ph p),
      Nat.mod_eq_of_lt (proper_count b d f pt p)] using h p

end W868.CayleyRootBalance

#print axioms W868.CayleyRootBalance.balanced_large
#print axioms W868.CayleyRootBalance.balanced_three
