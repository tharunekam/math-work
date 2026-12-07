import Mathlib

namespace Erdos132.SplitCutSpectrum
open Finset

/-- The binary digit-sum recurrence implies the sharp split inequality.
This is independent of any geometric or number-field transport. -/
theorem pop_add_bound (F : ℕ → ℕ) (zero : F 0=0)
    (even : ∀ n, F (2*n)=2*F n+n)
    (odd : ∀ n, F (2*n+1)=F n+F (n+1)+n)
    (a b : ℕ) : F a+F b+min a b≤F (a+b) := by
  have main : ∀ n : ℕ, ∀ a b : ℕ, a+b=n → F a+F b+min a b≤F n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b eq
      by_cases za : a=0
      · subst a
        simp at eq
        subst n
        simp [zero]
      by_cases zb : b=0
      · subst b
        simp at eq
        subst n
        simp [zero]
      let u := a/2
      let v := b/2
      have ea : a%2=0 ∨ a%2=1 := by omega
      have eb : b%2=0 ∨ b%2=1 := by omega
      rcases ea with ea|ea <;> rcases eb with eb|eb
      · have ha : a=2*u := by dsimp [u]; omega
        have hb : b=2*v := by dsimp [v]; omega
        have hn : n=2*(u+v) := by omega
        have h₁ := ih (u+v) (by omega) u v rfl
        rw [ha,hb,hn,even,even,even]
        by_cases h : u≤v
        · rw [min_eq_left (show 2*u≤2*v by omega)]
          rw [min_eq_left h] at h₁
          omega
        · rw [min_eq_right (show 2*v≤2*u by omega)]
          rw [min_eq_right (show v≤u by omega)] at h₁
          omega
      · have ha : a=2*u := by dsimp [u]; omega
        have hb : b=2*v+1 := by dsimp [v]; omega
        have hn : n=2*(u+v)+1 := by omega
        have h₁ := ih (u+v) (by omega) u v rfl
        have h₂ := ih (u+v+1) (by omega) u (v+1) (by omega)
        rw [ha,hb,hn,even,odd,odd]
        by_cases h : u≤v
        · rw [min_eq_left (show 2*u≤2*v+1 by omega)]
          rw [min_eq_left h] at h₁
          rw [min_eq_left (show u≤v+1 by omega)] at h₂
          omega
        · rw [min_eq_right (show 2*v+1≤2*u by omega)]
          rw [min_eq_right (show v≤u by omega)] at h₁
          rw [min_eq_right (show v+1≤u by omega)] at h₂
          omega
      · have ha : a=2*u+1 := by dsimp [u]; omega
        have hb : b=2*v := by dsimp [v]; omega
        have hn : n=2*(u+v)+1 := by omega
        have h₁ := ih (u+v) (by omega) u v rfl
        have h₂ := ih (u+v+1) (by omega) (u+1) v (by omega)
        rw [ha,hb,hn,odd,even,odd]
        by_cases h : u<v
        · rw [min_eq_left (show 2*u+1≤2*v by omega)]
          rw [min_eq_left h.le] at h₁
          rw [min_eq_left (show u+1≤v by omega)] at h₂
          omega
        · rw [min_eq_right (show 2*v≤2*u+1 by omega)]
          rw [min_eq_right (show v≤u by omega)] at h₁
          rw [min_eq_right (show v≤u+1 by omega)] at h₂
          omega
      · have ha : a=2*u+1 := by dsimp [u]; omega
        have hb : b=2*v+1 := by dsimp [v]; omega
        have hn : n=2*(u+v+1) := by omega
        have h₁ := ih (u+v+1) (by omega) u (v+1) (by omega)
        have h₂ := ih (u+v+1) (by omega) (u+1) v (by omega)
        rw [ha,hb,hn,odd,odd,even]
        by_cases h : u<v
        · rw [min_eq_left (show 2*u+1≤2*v+1 by omega)]
          rw [min_eq_left (show u≤v+1 by omega)] at h₁
          rw [min_eq_left (show u+1≤v by omega)] at h₂
          omega
        · by_cases he : u=v
          · rw [min_eq_left (show 2*u+1≤2*v+1 by omega)]
            rw [min_eq_left (show u≤v+1 by omega)] at h₁
            rw [min_eq_right (show v≤u+1 by omega)] at h₂
            omega
          · rw [min_eq_right (show 2*v+1≤2*u+1 by omega)]
            rw [min_eq_right (show v+1≤u by omega)] at h₁
            rw [min_eq_right (show v≤u+1 by omega)] at h₂
            omega
  exact main (a+b) a b rfl

/-- A recursive binary partition with a recorded number of crossing edges. -/
inductive CutTree where
  | empty : CutTree
  | leaf : CutTree
  | join (a b : CutTree) (cross : ℕ) : CutTree

def sites : CutTree → ℕ
  | .empty => 0
  | .leaf => 1
  | .join a b _ => sites a+sites b

def edges : CutTree → ℕ
  | .empty => 0
  | .leaf => 0
  | .join a b cross => edges a+edges b+cross

def Valid : CutTree → Prop
  | .empty => True
  | .leaf => True
  | .join a b cross => Valid a ∧ Valid b ∧ cross≤min (sites a) (sites b)

/-- Matching across every binary cut bounds the total edge count. -/
theorem cut_tree_bound (F : ℕ → ℕ) (zero : F 0=0)
    (even : ∀ n, F (2*n)=2*F n+n)
    (odd : ∀ n, F (2*n+1)=F n+F (n+1)+n)
    (t : CutTree) (valid : Valid t) : edges t≤F (sites t) := by
  induction t with
  | empty => simp [edges,sites,zero]
  | leaf => simp [edges,sites]
  | join a b cross ihA ihB =>
    change Valid a ∧ Valid b ∧ cross≤min (sites a) (sites b) at valid
    have ha := ihA valid.1
    have hb := ihB valid.2.1
    have hc := valid.2.2
    have h := pop_add_bound F zero even odd (sites a) (sites b)
    change edges a+edges b+cross≤F (sites a+sites b)
    omega

/-- If every label is heavy, each needs at least n+1 unordered edges. -/
theorem heavy_label_bound {X : Type*} (S : Finset X) (m : X → ℕ)
    (n B : ℕ) (heavy : ∀ d∈S, n<m d) (bound : ∑ d∈S,m d≤B) :
    S.card*(n+1)≤B := by
  calc
    S.card*(n+1) = ∑ d∈S,n+1 := by simp
    _ ≤ ∑ d∈S,m d := sum_le_sum (fun d hd => Nat.succ_le_of_lt (heavy d hd))
    _ ≤ B := bound

theorem rare_of_label_budget {X : Type*} (S : Finset X) (m : X → ℕ)
    (n B : ℕ) (bound : ∑ d∈S,m d≤B) (tooMany : B<S.card*(n+1)) :
    ∃ d∈S,m d≤n := by
  by_contra! none
  have h := heavy_label_bound S m n B none bound
  omega

end Erdos132.SplitCutSpectrum

#print axioms Erdos132.SplitCutSpectrum.pop_add_bound
#print axioms Erdos132.SplitCutSpectrum.cut_tree_bound
#print axioms Erdos132.SplitCutSpectrum.heavy_label_bound
#print axioms Erdos132.SplitCutSpectrum.rare_of_label_budget
