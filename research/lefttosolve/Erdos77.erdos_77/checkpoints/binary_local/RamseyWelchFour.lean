prelude
import RamseyWelch

namespace Erdos77Welch

def four (n : Nat) (a : Nat → Nat → Int) (i j k l : Nat) : Int :=
  dot n (fun x => a i x*a j x) (fun x => a k x*a l x)

private theorem mul_sign {a b : Int} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    a*b=1 ∨ a*b= -1 := by
  rcases ha with h|h <;> rcases hb with g|g <;> rw [h,g] <;> decide

private theorem repeated_left {n : Nat} (a : Nat → Nat → Int) (i j k : Nat)
    (sg : ∀x, x<n → a i x=1 ∨ a i x= -1) : four n a i j i k=dot n (a j) (a k) := by
  apply Erdos77TripleEnergy.total_congr
  intro x hx
  rcases sg x hx with h|h <;> simp [h]

private theorem repeated_right {n : Nat} (a : Nat → Nat → Int) (i j k : Nat)
    (sg : ∀x, x<n → a j x=1 ∨ a j x= -1) : four n a i j k j=dot n (a i) (a k) := by
  apply Erdos77TripleEnergy.total_congr
  intro x hx
  rcases sg x hx with h|h <;> simp [h]

/-- The four rows consist of the specified anchors 0 and 1 and two different
members of the remaining s rows. No orthogonality assumption is used. -/
theorem anchors_force_four {s n : Nat} (hs : 0<s) (a : Nat → Nat → Int) (T : Int)
    (sg : ∀i, i<s+2 → ∀x, x<n → a i x=1 ∨ a i x= -1)
    (pair : ∀i, i<s+2 → ∀j, j<s+2 → i≠j → dot n (a i) (a j)*dot n (a i) (a j)≤T)
    (gap : (n:Int)*(n:Int)+((2*s:Nat)-1:Int)*T<(n:Int)*(2*s:Nat)) :
    ∃ u, u<s ∧ ∃ v, v<s ∧ u≠v ∧
      T<four n a 0 (u+2) 1 (v+2)*four n a 0 (u+2) 1 (v+2) := by
  let anchor (i : Nat) : Nat := if i<s then 0 else 1
  let tail (i : Nat) : Nat := if i<s then i else i-s
  let b (i x : Nat) := a (anchor i) x*a (tail i+2) x
  have ha (i : Nat) : anchor i<s+2 := by unfold anchor; split <;> omega
  have ht (i : Nat) (hi : i<2*s) : tail i<s := by unfold tail; split <;> omega
  have sb (i : Nat) (hi : i<2*s) (x : Nat) (hx : x<n) : b i x=1 ∨ b i x= -1 := by
    have h:=ht i hi
    exact mul_sign (sg _ (ha i) x hx) (sg _ (by omega) x hx)
  obtain ⟨i,hi,j,hj,ne,big⟩:=large_correlation (m:=2*s) (n:=n) (by omega) b T sb gap
  have ti:=ht i hi
  have tj:=ht j hj
  change T<four n a (anchor i) (tail i+2) (anchor j) (tail j+2)*
    four n a (anchor i) (tail i+2) (anchor j) (tail j+2) at big
  have different : anchor i≠anchor j := by
    intro equal
    have neq : tail i+2≠tail j+2 := by
      by_cases p : i<s <;> by_cases q : j<s <;> simp [anchor,tail,p,q] at equal ⊢ <;> omega
    rw [←equal,repeated_left a (anchor i) (tail i+2) (tail j+2) (sg _ (ha i))] at big
    have h:=pair (tail i+2) (by omega) (tail j+2) (by omega) neq
    omega
  have tails : tail i≠tail j := by
    intro equal
    rw [←equal,repeated_right a (anchor i) (tail i+2) (anchor j) (sg _ (by omega))] at big
    have h:=pair (anchor i) (ha i) (anchor j) (ha j) different
    omega
  by_cases i0 : i<s
  · have j1 : ¬j<s := by intro h; exact different (by simp [anchor,i0,h])
    refine ⟨tail i,ti,tail j,tj,tails,?_⟩
    simpa only [anchor,if_pos i0,if_neg j1] using big
  · have j0 : j<s := by
      by_cases h : j<s
      · exact h
      · exact (different (by simp [anchor,i0,h])).elim
    refine ⟨tail j,tj,tail i,ti,Ne.symm tails,?_⟩
    have symm (u v w z : Nat) : four n a u v w z=four n a w z u v := by
      apply Erdos77TripleEnergy.total_congr
      intro x _
      exact Int.mul_comm _ _
    rw [symm (anchor i) (tail i+2)] at big
    simpa only [anchor,if_pos j0,if_neg i0] using big

end Erdos77Welch

#print axioms Erdos77Welch.anchors_force_four
