prelude
import Init.Data.Nat.Dvd
import Init.Data.Fin.Lemmas
import Init.Omega

/-! Arithmetic of the shape with six distinct cross differences between
positions `{0,a}` and `{b,b+j,b+B}`. Set `t = b-a`, so the two triples of
divisors are `t,t+j,t+B` and `t+a,t+a+j,t+a+B`. -/
namespace SixDivisorWidth

def hit (p x j B : Nat) : Prop := p ∣ x ∨ p ∣ x+j ∨ p ∣ x+B

/-- If both triples contain a multiple of p, CRT compatibility forces p to divide a. -/
theorem commonModulus (p t a j B z : Nat)
    (first : (t+a) ∣ z ∧ (t+a+j) ∣ z ∧ (t+a+B) ∣ z)
    (other : t ∣ z+a ∧ (t+j) ∣ z+a ∧ (t+B) ∣ z+a)
    (h : hit p (t+a) j B) (h' : hit p t j B) : p ∣ a := by
  have hz : p ∣ z := by
    rcases h with h | h | h
    · exact Nat.dvd_trans h first.1
    · exact Nat.dvd_trans h first.2.1
    · exact Nat.dvd_trans h first.2.2
  have hz' : p ∣ z+a := by
    rcases h' with h' | h' | h'
    · exact Nat.dvd_trans h' other.1
    · exact Nat.dvd_trans h' other.2.1
    · exact Nat.dvd_trans h' other.2.2
  exact (Nat.dvd_add_iff_right hz).mpr hz'

private def hasMultiple (p x j B : Nat) : Bool :=
  (x%p == 0) || ((x+j)%p == 0) || ((x+B)%p == 0)

private theorem hasMultiple_iff (p x j B : Nat) : hasMultiple p x j B = true ↔ hit p x j B := by
  simp [hasMultiple, hit, Nat.dvd_iff_mod_eq_zero, or_assoc]

private def permits (p t a j B : Nat) : Bool :=
  (!(hasMultiple p (t+a) j B) || !(hasMultiple p t j B)) || (a%p == 0)

private theorem permits_of_compatible (p t a j B : Nat)
    (h : hit p (t+a) j B → hit p t j B → p ∣ a) : permits p t a j B = true := by
  cases left : hasMultiple p (t+a) j B <;> cases right : hasMultiple p t j B <;>
    simp only [permits,left,right,Bool.not_true,Bool.not_false,Bool.true_or,Bool.false_or,beq_iff_eq]
  exact Nat.mod_eq_zero_of_dvd (h ((hasMultiple_iff ..).mp left) ((hasMultiple_iff ..).mp right))

private def checked (t a j B : Nat) : Bool :=
  !(permits 2 t a j B && permits 3 t a j B) ||
    (decide (6≤a+B) && (!(a+B == 6) || !((t+a+B)%3 == 0)))

private theorem fromCheck {t a j B : Nat} (q : checked t a j B = true)
    (p2 : hit 2 (t+a) j B → hit 2 t j B → 2 ∣ a)
    (p3 : hit 3 (t+a) j B → hit 3 t j B → 3 ∣ a) :
    6≤a+B ∧ (a+B=6 → ¬3∣(t+a+B)) := by
  have p := permits_of_compatible 2 t a j B p2
  have r := permits_of_compatible 3 t a j B p3
  simp [checked,p,r,Nat.dvd_iff_mod_eq_zero] at q ⊢
  exact ⟨q.1,fun e => q.2.resolve_left (by simpa [e])⟩

private theorem shape_1_2_4 : ∀ t : Fin 6, checked t.val 1 2 4 = true := by decide
private theorem shape_1_2_5 : ∀ t : Fin 6, checked t.val 1 2 5 = true := by decide
private theorem shape_1_3_5 : ∀ t : Fin 6, checked t.val 1 3 5 = true := by decide
private theorem shape_2_1_4 : ∀ t : Fin 6, checked t.val 2 1 4 = true := by decide
private theorem shape_2_3_4 : ∀ t : Fin 6, checked t.val 2 3 4 = true := by decide
private theorem shape_3_1_2 : ∀ t : Fin 6, checked t.val 3 1 2 = true := by decide
private theorem shape_4_1_2 : ∀ t : Fin 6, checked t.val 4 1 2 = true := by decide

private theorem periodicDvd (p t c : Nat) (d : p ∣ 6) :
    (p ∣ t%6+c) ↔ p ∣ t+c := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod_eq_add_mod_right c (Nat.mod_mod_of_dvd t d)]

private theorem periodicHit (p t a j B : Nat) (d : p ∣ 6) :
    hit p (t%6+a) j B ↔ hit p (t+a) j B := by
  simp only [hit, Nat.add_assoc, periodicDvd p t _ d]

private theorem finiteTable : ∀ a j B : Fin 7, 1≤a.val → 1≤j.val → j.val<B.val → a.val≠j.val → a.val+j.val≠B.val → a.val≠B.val → a.val+B.val≤6 →
    (a.val=1 ∧ j.val=2 ∧ B.val=4) ∨ (a.val=1 ∧ j.val=2 ∧ B.val=5) ∨ (a.val=1 ∧ j.val=3 ∧ B.val=5) ∨ (a.val=2 ∧ j.val=1 ∧ B.val=4) ∨ (a.val=2 ∧ j.val=3 ∧ B.val=4) ∨ (a.val=3 ∧ j.val=1 ∧ B.val=2) ∨ (a.val=4 ∧ j.val=1 ∧ B.val=2) := by decide

private theorem finiteShapes (a j B : Nat) (ap : 1≤a) (jp : 1≤j) (jb : j<B)
    (d1 : a≠j) (d2 : a+j≠B) (d3 : a≠B) (small : a+B≤6) :
    (a=1 ∧ j=2 ∧ B=4) ∨ (a=1 ∧ j=2 ∧ B=5) ∨ (a=1 ∧ j=3 ∧ B=5) ∨ (a=2 ∧ j=1 ∧ B=4) ∨ (a=2 ∧ j=3 ∧ B=4) ∨ (a=3 ∧ j=1 ∧ B=2) ∨ (a=4 ∧ j=1 ∧ B=2) := by
  let aa : Fin 7 := ⟨a, by omega⟩
  let jj : Fin 7 := ⟨j, by omega⟩
  let BB : Fin 7 := ⟨B, by omega⟩
  exact finiteTable aa jj BB ap jp jb d1 d2 d3 small

/-- Presburger form of the small-span classification. The two triples are
disjoint exactly when the nonzero left gap is different from the three
positive gaps within the right triple. -/
theorem spanRestrictions (t a j B : Nat) (apos : 1 ≤ a) (jpos : 1 ≤ j) (jB : j < B)
    (distinct₁ : a ≠ j) (distinct₂ : a+j ≠ B) (distinct₃ : a ≠ B)
    (atTwo : hit 2 (t+a) j B → hit 2 t j B → 2 ∣ a)
    (atThree : hit 3 (t+a) j B → hit 3 t j B → 3 ∣ a) :
    6 ≤ a+B ∧ (a+B=6 → ¬ 3 ∣ (t+a+B)) := by
  by_cases large : 7 ≤ a+B
  · omega
  have boundSmall : a+B≤6 := Nat.le_of_lt_succ (Nat.lt_of_not_ge large)
  have transTwo := periodicHit 2 t a j B (by decide)
  have transThree := periodicHit 3 t a j B (by decide)
  have two : hit 2 (t%6+a) j B → hit 2 (t%6) j B → 2 ∣ a := by
    intro h g
    apply atTwo (transTwo.mp h)
    exact ((by simpa using periodicHit 2 t 0 j B (by decide)) : hit 2 (t%6) j B ↔ hit 2 t j B).mp g
  have three : hit 3 (t%6+a) j B → hit 3 (t%6) j B → 3 ∣ a := by
    intro h g
    apply atThree (transThree.mp h)
    exact ((by simpa using periodicHit 3 t 0 j B (by decide)) : hit 3 (t%6) j B ↔ hit 3 t j B).mp g
  have shapes := finiteShapes a j B apos jpos jB distinct₁ distinct₂ distinct₃ boundSmall
  let q : Fin 6 := ⟨t%6, Nat.mod_lt _ (by decide)⟩
  have answer : 6 ≤ a+B ∧ (a+B=6 → ¬ 3 ∣ (t%6+a+B)) := by
    rcases shapes with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact fromCheck (shape_1_2_4 q) two three
    · exact fromCheck (shape_1_2_5 q) two three
    · exact fromCheck (shape_1_3_5 q) two three
    · exact fromCheck (shape_2_1_4 q) two three
    · exact fromCheck (shape_2_3_4 q) two three
    · exact fromCheck (shape_3_1_2 q) two three
    · exact fromCheck (shape_4_1_2 q) two three
  refine ⟨answer.1, fun eqs hd => answer.2 eqs ?_⟩
  simpa only [Nat.add_assoc] using (periodicDvd 3 t (a+B) (by decide)).mpr (by simpa only [Nat.add_assoc] using hd)

/-- Given the bordering-hit bound from the smallest divisor of the shape,
its six distinct rows cannot make a longer window than the construction. -/
theorem widthBound (w n t a j B z : Nat)
    (bound : w + 1 ≤ 3*t) (maxDivisor : t+a+B ≤ n)
    (apos : 1 ≤ a) (jpos : 1 ≤ j) (jB : j < B)
    (distinct₁ : a ≠ j) (distinct₂ : a+j ≠ B) (distinct₃ : a ≠ B)
    (first : (t+a) ∣ z ∧ (t+a+j) ∣ z ∧ (t+a+B) ∣ z)
    (other : t ∣ z+a ∧ (t+j) ∣ z+a ∧ (t+B) ∣ z+a) :
    w+19 ≤ 3*n ∧ (3 ∣ n → w+22 ≤ 3*n) := by
  have restriction := spanRestrictions t a j B apos jpos jB distinct₁ distinct₂ distinct₃
    (commonModulus 2 t a j B z first other) (commonModulus 3 t a j B z first other)
  clear first other distinct₁ distinct₂ distinct₃ jpos jB apos
  omega

#print axioms commonModulus
#print axioms spanRestrictions
#print axioms widthBound
end SixDivisorWidth
