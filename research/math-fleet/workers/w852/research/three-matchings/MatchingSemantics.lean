import Lean
import MatchingChecks

namespace ThreeMatching
open Certificate

universe u v
variable {R : Type u} {C : Type v}

def Apart (r : Nat → R) (c : Nat → C) (i j : Nat) : Prop :=
  r i ≠ r j ∧ c i ≠ c j

def Matching (r : Nat → R) (c : Nat → C) (block : Nat) : Prop :=
  Apart r c (3*block) (3*block+1) ∧ Apart r c (3*block) (3*block+2) ∧
    Apart r c (3*block+1) (3*block+2)

def SameEdge (r : Nat → R) (c : Nat → C) (i j : Nat) : Prop :=
  r i = r j ∧ c i = c j

def InBlock (r : Nat → R) (c : Nat → C) (i block : Nat) : Prop :=
  SameEdge r c i (3*block) ∨ SameEdge r c i (3*block+1) ∨ SameEdge r c i (3*block+2)

def Contained (r : Nat → R) (c : Nat → C) (left right : Nat) : Prop :=
  InBlock r c (3*left) right ∧ InBlock r c (3*left+1) right ∧ InBlock r c (3*left+2) right

def Rainbow (r : Nat → R) (c : Nat → C) : Prop :=
  ∃ i j k : Fin 3, Apart r c i.val (3+j.val) ∧
    Apart r c i.val (6+k.val) ∧ Apart r c (3+j.val) (6+k.val)

/-- An atom represents equality of two row labels or two column labels. -/
private def atom (r : Nat → R) (c : Nat → C) : Nat → Prop
  | 0 => r 0 = r 1
  | 1 => r 0 = r 2
  | 2 => r 0 = r 3
  | 3 => r 0 = r 4
  | 4 => r 0 = r 5
  | 5 => r 0 = r 6
  | 6 => r 0 = r 7
  | 7 => r 0 = r 8
  | 8 => r 1 = r 2
  | 9 => r 1 = r 3
  | 10 => r 1 = r 4
  | 11 => r 1 = r 5
  | 12 => r 1 = r 6
  | 13 => r 1 = r 7
  | 14 => r 1 = r 8
  | 15 => r 2 = r 3
  | 16 => r 2 = r 4
  | 17 => r 2 = r 5
  | 18 => r 2 = r 6
  | 19 => r 2 = r 7
  | 20 => r 2 = r 8
  | 21 => r 3 = r 4
  | 22 => r 3 = r 5
  | 23 => r 3 = r 6
  | 24 => r 3 = r 7
  | 25 => r 3 = r 8
  | 26 => r 4 = r 5
  | 27 => r 4 = r 6
  | 28 => r 4 = r 7
  | 29 => r 4 = r 8
  | 30 => r 5 = r 6
  | 31 => r 5 = r 7
  | 32 => r 5 = r 8
  | 33 => r 6 = r 7
  | 34 => r 6 = r 8
  | 35 => r 7 = r 8
  | 36 => c 0 = c 1
  | 37 => c 0 = c 2
  | 38 => c 0 = c 3
  | 39 => c 0 = c 4
  | 40 => c 0 = c 5
  | 41 => c 0 = c 6
  | 42 => c 0 = c 7
  | 43 => c 0 = c 8
  | 44 => c 1 = c 2
  | 45 => c 1 = c 3
  | 46 => c 1 = c 4
  | 47 => c 1 = c 5
  | 48 => c 1 = c 6
  | 49 => c 1 = c 7
  | 50 => c 1 = c 8
  | 51 => c 2 = c 3
  | 52 => c 2 = c 4
  | 53 => c 2 = c 5
  | 54 => c 2 = c 6
  | 55 => c 2 = c 7
  | 56 => c 2 = c 8
  | 57 => c 3 = c 4
  | 58 => c 3 = c 5
  | 59 => c 3 = c 6
  | 60 => c 3 = c 7
  | 61 => c 3 = c 8
  | 62 => c 4 = c 5
  | 63 => c 4 = c 6
  | 64 => c 4 = c 7
  | 65 => c 4 = c 8
  | 66 => c 5 = c 6
  | 67 => c 5 = c 7
  | 68 => c 5 = c 8
  | 69 => c 6 = c 7
  | 70 => c 6 = c 8
  | 71 => c 7 = c 8
  | _ => False

private def interp (x : Nat → Prop) (l : Nat) : Prop :=
  if l % 2 = 0 then x (l / 2) else ¬ x (l / 2)

private theorem opposite_sound (x : Nat → Prop) (l : Nat) :
    interp x l → ¬ interp x (Certificate.opposite l) := by
  by_cases h : l % 2 = 0
  · have ho : (l+1) % 2 ≠ 0 := by omega
    have hd : (l+1) / 2 = l / 2 := by omega
    simpa [interp, Certificate.opposite, h, ho, hd] using (fun (a : x (l/2)) (b : ¬ x (l/2)) => b a)
  · have ho : (l-1) % 2 = 0 := by omega
    have hd : (l-1) / 2 = l / 2 := by omega
    simp [interp, Certificate.opposite, h, ho, hd]

private theorem sat1 {p : Nat → Prop} {x0 : Nat}
    (h : p x0) : W93Rup.Satisfied p [x0] := by
  exact ⟨x0, by simp, h⟩

private theorem sat3 {p : Nat → Prop} {x0 x1 x2 : Nat}
    (h : p x0 ∨ p x1 ∨ p x2) : W93Rup.Satisfied p [x0,x1,x2] := by
  rcases h with h | h | h
  · exact ⟨x0, by simp, h⟩
  · exact ⟨x1, by simp, h⟩
  · exact ⟨x2, by simp, h⟩

private theorem sat6 {p : Nat → Prop} {x0 x1 x2 x3 x4 x5 : Nat}
    (h : p x0 ∨ p x1 ∨ p x2 ∨ p x3 ∨ p x4 ∨ p x5) : W93Rup.Satisfied p [x0,x1,x2,x3,x4,x5] := by
  rcases h with h | h | h | h | h | h
  · exact ⟨x0, by simp, h⟩
  · exact ⟨x1, by simp, h⟩
  · exact ⟨x2, by simp, h⟩
  · exact ⟨x3, by simp, h⟩
  · exact ⟨x4, by simp, h⟩
  · exact ⟨x5, by simp, h⟩

private theorem negTwo {a b t : Prop} (f : a → b → t) : ¬a ∨ ¬b ∨ t := by
  classical
  by_cases x : a
  · by_cases y : b
    · exact Or.inr (Or.inr (f x y))
    · exact Or.inr (Or.inl y)
  · exact Or.inl x

private theorem negSix {a b c d e f : Prop} (h : a → b → c → d → e → f → False) :
    ¬a ∨ ¬b ∨ ¬c ∨ ¬d ∨ ¬e ∨ ¬f := by
  classical
  by_cases h₁ : a <;> by_cases h₂ : b <;> by_cases h₃ : c <;>
    by_cases h₄ : d <;> by_cases h₅ : e <;> by_cases h₆ : f <;>
    simp_all

private theorem collision (r : Nat → R) (c : Nat → C) (i j k : Fin 3)
    (h : ¬ Rainbow r c) :
    r i.val = r (3+j.val) ∨ c i.val = c (3+j.val) ∨
    r i.val = r (6+k.val) ∨ c i.val = c (6+k.val) ∨
    r (3+j.val) = r (6+k.val) ∨ c (3+j.val) = c (6+k.val) := by
  classical
  by_cases h₁ : r i.val = r (3+j.val)
  · exact Or.inl h₁
  by_cases h₂ : c i.val = c (3+j.val)
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : r i.val = r (6+k.val)
  · exact Or.inr (Or.inr (Or.inl h₃))
  by_cases h₄ : c i.val = c (6+k.val)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h₄)))
  by_cases h₅ : r (3+j.val) = r (6+k.val)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h₅))))
  by_cases h₆ : c (3+j.val) = c (6+k.val)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h₆))))
  exact False.elim (h ⟨i,j,k,⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem sound0 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 0 ≤ i) (hi : i < 24) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid12 : i < 12
  · by_cases mid6 : i < 6
    · by_cases mid3 : i < 3
      · by_cases mid1 : i < 1
        · have hx : i = 0 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 3) (x2 := 16) (negTwo (a := r 0 = r 1) (b := r 0 = r 2) (t := r 1 = r 2) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid2 : i < 2
          · have hx : i = 1 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 17) (x2 := 2) (negTwo (a := r 0 = r 1) (b := r 1 = r 2) (t := r 0 = r 2) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 2 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 17) (x2 := 0) (negTwo (a := r 0 = r 2) (b := r 1 = r 2) (t := r 0 = r 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid4 : i < 4
        · have hx : i = 3 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 5) (x2 := 18) (negTwo (a := r 0 = r 1) (b := r 0 = r 3) (t := r 1 = r 3) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid5 : i < 5
          · have hx : i = 4 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 19) (x2 := 4) (negTwo (a := r 0 = r 1) (b := r 1 = r 3) (t := r 0 = r 3) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 5 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 19) (x2 := 0) (negTwo (a := r 0 = r 3) (b := r 1 = r 3) (t := r 0 = r 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid9 : i < 9
      · by_cases mid7 : i < 7
        · have hx : i = 6 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 7) (x2 := 20) (negTwo (a := r 0 = r 1) (b := r 0 = r 4) (t := r 1 = r 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid8 : i < 8
          · have hx : i = 7 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 21) (x2 := 6) (negTwo (a := r 0 = r 1) (b := r 1 = r 4) (t := r 0 = r 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 8 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 21) (x2 := 0) (negTwo (a := r 0 = r 4) (b := r 1 = r 4) (t := r 0 = r 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid10 : i < 10
        · have hx : i = 9 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 9) (x2 := 22) (negTwo (a := r 0 = r 1) (b := r 0 = r 5) (t := r 1 = r 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid11 : i < 11
          · have hx : i = 10 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 23) (x2 := 8) (negTwo (a := r 0 = r 1) (b := r 1 = r 5) (t := r 0 = r 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 11 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 9) (x1 := 23) (x2 := 0) (negTwo (a := r 0 = r 5) (b := r 1 = r 5) (t := r 0 = r 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid18 : i < 18
    · by_cases mid15 : i < 15
      · by_cases mid13 : i < 13
        · have hx : i = 12 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 11) (x2 := 24) (negTwo (a := r 0 = r 1) (b := r 0 = r 6) (t := r 1 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid14 : i < 14
          · have hx : i = 13 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 25) (x2 := 10) (negTwo (a := r 0 = r 1) (b := r 1 = r 6) (t := r 0 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 14 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 11) (x1 := 25) (x2 := 0) (negTwo (a := r 0 = r 6) (b := r 1 = r 6) (t := r 0 = r 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid16 : i < 16
        · have hx : i = 15 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 13) (x2 := 26) (negTwo (a := r 0 = r 1) (b := r 0 = r 7) (t := r 1 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid17 : i < 17
          · have hx : i = 16 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 27) (x2 := 12) (negTwo (a := r 0 = r 1) (b := r 1 = r 7) (t := r 0 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 17 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 13) (x1 := 27) (x2 := 0) (negTwo (a := r 0 = r 7) (b := r 1 = r 7) (t := r 0 = r 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid21 : i < 21
      · by_cases mid19 : i < 19
        · have hx : i = 18 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 15) (x2 := 28) (negTwo (a := r 0 = r 1) (b := r 0 = r 8) (t := r 1 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid20 : i < 20
          · have hx : i = 19 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 1) (x1 := 29) (x2 := 14) (negTwo (a := r 0 = r 1) (b := r 1 = r 8) (t := r 0 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 20 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 15) (x1 := 29) (x2 := 0) (negTwo (a := r 0 = r 8) (b := r 1 = r 8) (t := r 0 = r 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid22 : i < 22
        · have hx : i = 21 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 5) (x2 := 30) (negTwo (a := r 0 = r 2) (b := r 0 = r 3) (t := r 2 = r 3) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid23 : i < 23
          · have hx : i = 22 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 31) (x2 := 4) (negTwo (a := r 0 = r 2) (b := r 2 = r 3) (t := r 0 = r 3) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 23 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 31) (x2 := 2) (negTwo (a := r 0 = r 3) (b := r 2 = r 3) (t := r 0 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound24 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 24 ≤ i) (hi : i < 48) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid36 : i < 36
  · by_cases mid30 : i < 30
    · by_cases mid27 : i < 27
      · by_cases mid25 : i < 25
        · have hx : i = 24 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 7) (x2 := 32) (negTwo (a := r 0 = r 2) (b := r 0 = r 4) (t := r 2 = r 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid26 : i < 26
          · have hx : i = 25 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 33) (x2 := 6) (negTwo (a := r 0 = r 2) (b := r 2 = r 4) (t := r 0 = r 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 26 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 33) (x2 := 2) (negTwo (a := r 0 = r 4) (b := r 2 = r 4) (t := r 0 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid28 : i < 28
        · have hx : i = 27 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 9) (x2 := 34) (negTwo (a := r 0 = r 2) (b := r 0 = r 5) (t := r 2 = r 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid29 : i < 29
          · have hx : i = 28 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 35) (x2 := 8) (negTwo (a := r 0 = r 2) (b := r 2 = r 5) (t := r 0 = r 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 29 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 9) (x1 := 35) (x2 := 2) (negTwo (a := r 0 = r 5) (b := r 2 = r 5) (t := r 0 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid33 : i < 33
      · by_cases mid31 : i < 31
        · have hx : i = 30 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 11) (x2 := 36) (negTwo (a := r 0 = r 2) (b := r 0 = r 6) (t := r 2 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid32 : i < 32
          · have hx : i = 31 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 37) (x2 := 10) (negTwo (a := r 0 = r 2) (b := r 2 = r 6) (t := r 0 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 32 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 11) (x1 := 37) (x2 := 2) (negTwo (a := r 0 = r 6) (b := r 2 = r 6) (t := r 0 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid34 : i < 34
        · have hx : i = 33 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 13) (x2 := 38) (negTwo (a := r 0 = r 2) (b := r 0 = r 7) (t := r 2 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid35 : i < 35
          · have hx : i = 34 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 39) (x2 := 12) (negTwo (a := r 0 = r 2) (b := r 2 = r 7) (t := r 0 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 35 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 13) (x1 := 39) (x2 := 2) (negTwo (a := r 0 = r 7) (b := r 2 = r 7) (t := r 0 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid42 : i < 42
    · by_cases mid39 : i < 39
      · by_cases mid37 : i < 37
        · have hx : i = 36 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 15) (x2 := 40) (negTwo (a := r 0 = r 2) (b := r 0 = r 8) (t := r 2 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid38 : i < 38
          · have hx : i = 37 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 3) (x1 := 41) (x2 := 14) (negTwo (a := r 0 = r 2) (b := r 2 = r 8) (t := r 0 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 38 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 15) (x1 := 41) (x2 := 2) (negTwo (a := r 0 = r 8) (b := r 2 = r 8) (t := r 0 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid40 : i < 40
        · have hx : i = 39 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 7) (x2 := 42) (negTwo (a := r 0 = r 3) (b := r 0 = r 4) (t := r 3 = r 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid41 : i < 41
          · have hx : i = 40 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 43) (x2 := 6) (negTwo (a := r 0 = r 3) (b := r 3 = r 4) (t := r 0 = r 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 41 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 43) (x2 := 4) (negTwo (a := r 0 = r 4) (b := r 3 = r 4) (t := r 0 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid45 : i < 45
      · by_cases mid43 : i < 43
        · have hx : i = 42 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 9) (x2 := 44) (negTwo (a := r 0 = r 3) (b := r 0 = r 5) (t := r 3 = r 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid44 : i < 44
          · have hx : i = 43 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 45) (x2 := 8) (negTwo (a := r 0 = r 3) (b := r 3 = r 5) (t := r 0 = r 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 44 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 9) (x1 := 45) (x2 := 4) (negTwo (a := r 0 = r 5) (b := r 3 = r 5) (t := r 0 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid46 : i < 46
        · have hx : i = 45 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 11) (x2 := 46) (negTwo (a := r 0 = r 3) (b := r 0 = r 6) (t := r 3 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid47 : i < 47
          · have hx : i = 46 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 47) (x2 := 10) (negTwo (a := r 0 = r 3) (b := r 3 = r 6) (t := r 0 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 47 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 11) (x1 := 47) (x2 := 4) (negTwo (a := r 0 = r 6) (b := r 3 = r 6) (t := r 0 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound48 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 48 ≤ i) (hi : i < 72) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid60 : i < 60
  · by_cases mid54 : i < 54
    · by_cases mid51 : i < 51
      · by_cases mid49 : i < 49
        · have hx : i = 48 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 13) (x2 := 48) (negTwo (a := r 0 = r 3) (b := r 0 = r 7) (t := r 3 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid50 : i < 50
          · have hx : i = 49 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 49) (x2 := 12) (negTwo (a := r 0 = r 3) (b := r 3 = r 7) (t := r 0 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 50 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 13) (x1 := 49) (x2 := 4) (negTwo (a := r 0 = r 7) (b := r 3 = r 7) (t := r 0 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid52 : i < 52
        · have hx : i = 51 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 15) (x2 := 50) (negTwo (a := r 0 = r 3) (b := r 0 = r 8) (t := r 3 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid53 : i < 53
          · have hx : i = 52 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 5) (x1 := 51) (x2 := 14) (negTwo (a := r 0 = r 3) (b := r 3 = r 8) (t := r 0 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 53 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 15) (x1 := 51) (x2 := 4) (negTwo (a := r 0 = r 8) (b := r 3 = r 8) (t := r 0 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid57 : i < 57
      · by_cases mid55 : i < 55
        · have hx : i = 54 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 9) (x2 := 52) (negTwo (a := r 0 = r 4) (b := r 0 = r 5) (t := r 4 = r 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid56 : i < 56
          · have hx : i = 55 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 53) (x2 := 8) (negTwo (a := r 0 = r 4) (b := r 4 = r 5) (t := r 0 = r 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 56 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 9) (x1 := 53) (x2 := 6) (negTwo (a := r 0 = r 5) (b := r 4 = r 5) (t := r 0 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid58 : i < 58
        · have hx : i = 57 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 11) (x2 := 54) (negTwo (a := r 0 = r 4) (b := r 0 = r 6) (t := r 4 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid59 : i < 59
          · have hx : i = 58 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 55) (x2 := 10) (negTwo (a := r 0 = r 4) (b := r 4 = r 6) (t := r 0 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 59 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 11) (x1 := 55) (x2 := 6) (negTwo (a := r 0 = r 6) (b := r 4 = r 6) (t := r 0 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid66 : i < 66
    · by_cases mid63 : i < 63
      · by_cases mid61 : i < 61
        · have hx : i = 60 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 13) (x2 := 56) (negTwo (a := r 0 = r 4) (b := r 0 = r 7) (t := r 4 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid62 : i < 62
          · have hx : i = 61 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 57) (x2 := 12) (negTwo (a := r 0 = r 4) (b := r 4 = r 7) (t := r 0 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 62 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 13) (x1 := 57) (x2 := 6) (negTwo (a := r 0 = r 7) (b := r 4 = r 7) (t := r 0 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid64 : i < 64
        · have hx : i = 63 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 15) (x2 := 58) (negTwo (a := r 0 = r 4) (b := r 0 = r 8) (t := r 4 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid65 : i < 65
          · have hx : i = 64 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 7) (x1 := 59) (x2 := 14) (negTwo (a := r 0 = r 4) (b := r 4 = r 8) (t := r 0 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 65 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 15) (x1 := 59) (x2 := 6) (negTwo (a := r 0 = r 8) (b := r 4 = r 8) (t := r 0 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid69 : i < 69
      · by_cases mid67 : i < 67
        · have hx : i = 66 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 9) (x1 := 11) (x2 := 60) (negTwo (a := r 0 = r 5) (b := r 0 = r 6) (t := r 5 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid68 : i < 68
          · have hx : i = 67 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 9) (x1 := 61) (x2 := 10) (negTwo (a := r 0 = r 5) (b := r 5 = r 6) (t := r 0 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 68 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 11) (x1 := 61) (x2 := 8) (negTwo (a := r 0 = r 6) (b := r 5 = r 6) (t := r 0 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid70 : i < 70
        · have hx : i = 69 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 9) (x1 := 13) (x2 := 62) (negTwo (a := r 0 = r 5) (b := r 0 = r 7) (t := r 5 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid71 : i < 71
          · have hx : i = 70 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 9) (x1 := 63) (x2 := 12) (negTwo (a := r 0 = r 5) (b := r 5 = r 7) (t := r 0 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 71 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 13) (x1 := 63) (x2 := 8) (negTwo (a := r 0 = r 7) (b := r 5 = r 7) (t := r 0 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound72 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 72 ≤ i) (hi : i < 96) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid84 : i < 84
  · by_cases mid78 : i < 78
    · by_cases mid75 : i < 75
      · by_cases mid73 : i < 73
        · have hx : i = 72 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 9) (x1 := 15) (x2 := 64) (negTwo (a := r 0 = r 5) (b := r 0 = r 8) (t := r 5 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid74 : i < 74
          · have hx : i = 73 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 9) (x1 := 65) (x2 := 14) (negTwo (a := r 0 = r 5) (b := r 5 = r 8) (t := r 0 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 74 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 15) (x1 := 65) (x2 := 8) (negTwo (a := r 0 = r 8) (b := r 5 = r 8) (t := r 0 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid76 : i < 76
        · have hx : i = 75 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 11) (x1 := 13) (x2 := 66) (negTwo (a := r 0 = r 6) (b := r 0 = r 7) (t := r 6 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid77 : i < 77
          · have hx : i = 76 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 11) (x1 := 67) (x2 := 12) (negTwo (a := r 0 = r 6) (b := r 6 = r 7) (t := r 0 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 77 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 13) (x1 := 67) (x2 := 10) (negTwo (a := r 0 = r 7) (b := r 6 = r 7) (t := r 0 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid81 : i < 81
      · by_cases mid79 : i < 79
        · have hx : i = 78 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 11) (x1 := 15) (x2 := 68) (negTwo (a := r 0 = r 6) (b := r 0 = r 8) (t := r 6 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid80 : i < 80
          · have hx : i = 79 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 11) (x1 := 69) (x2 := 14) (negTwo (a := r 0 = r 6) (b := r 6 = r 8) (t := r 0 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 80 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 15) (x1 := 69) (x2 := 10) (negTwo (a := r 0 = r 8) (b := r 6 = r 8) (t := r 0 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid82 : i < 82
        · have hx : i = 81 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 13) (x1 := 15) (x2 := 70) (negTwo (a := r 0 = r 7) (b := r 0 = r 8) (t := r 7 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid83 : i < 83
          · have hx : i = 82 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 13) (x1 := 71) (x2 := 14) (negTwo (a := r 0 = r 7) (b := r 7 = r 8) (t := r 0 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 83 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 15) (x1 := 71) (x2 := 12) (negTwo (a := r 0 = r 8) (b := r 7 = r 8) (t := r 0 = r 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid90 : i < 90
    · by_cases mid87 : i < 87
      · by_cases mid85 : i < 85
        · have hx : i = 84 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 19) (x2 := 30) (negTwo (a := r 1 = r 2) (b := r 1 = r 3) (t := r 2 = r 3) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid86 : i < 86
          · have hx : i = 85 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 31) (x2 := 18) (negTwo (a := r 1 = r 2) (b := r 2 = r 3) (t := r 1 = r 3) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 86 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 31) (x2 := 16) (negTwo (a := r 1 = r 3) (b := r 2 = r 3) (t := r 1 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid88 : i < 88
        · have hx : i = 87 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 21) (x2 := 32) (negTwo (a := r 1 = r 2) (b := r 1 = r 4) (t := r 2 = r 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid89 : i < 89
          · have hx : i = 88 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 33) (x2 := 20) (negTwo (a := r 1 = r 2) (b := r 2 = r 4) (t := r 1 = r 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 89 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 21) (x1 := 33) (x2 := 16) (negTwo (a := r 1 = r 4) (b := r 2 = r 4) (t := r 1 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid93 : i < 93
      · by_cases mid91 : i < 91
        · have hx : i = 90 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 23) (x2 := 34) (negTwo (a := r 1 = r 2) (b := r 1 = r 5) (t := r 2 = r 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid92 : i < 92
          · have hx : i = 91 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 35) (x2 := 22) (negTwo (a := r 1 = r 2) (b := r 2 = r 5) (t := r 1 = r 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 92 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 23) (x1 := 35) (x2 := 16) (negTwo (a := r 1 = r 5) (b := r 2 = r 5) (t := r 1 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid94 : i < 94
        · have hx : i = 93 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 25) (x2 := 36) (negTwo (a := r 1 = r 2) (b := r 1 = r 6) (t := r 2 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid95 : i < 95
          · have hx : i = 94 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 37) (x2 := 24) (negTwo (a := r 1 = r 2) (b := r 2 = r 6) (t := r 1 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 95 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 25) (x1 := 37) (x2 := 16) (negTwo (a := r 1 = r 6) (b := r 2 = r 6) (t := r 1 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound96 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 96 ≤ i) (hi : i < 120) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid108 : i < 108
  · by_cases mid102 : i < 102
    · by_cases mid99 : i < 99
      · by_cases mid97 : i < 97
        · have hx : i = 96 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 27) (x2 := 38) (negTwo (a := r 1 = r 2) (b := r 1 = r 7) (t := r 2 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid98 : i < 98
          · have hx : i = 97 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 39) (x2 := 26) (negTwo (a := r 1 = r 2) (b := r 2 = r 7) (t := r 1 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 98 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 27) (x1 := 39) (x2 := 16) (negTwo (a := r 1 = r 7) (b := r 2 = r 7) (t := r 1 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid100 : i < 100
        · have hx : i = 99 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 29) (x2 := 40) (negTwo (a := r 1 = r 2) (b := r 1 = r 8) (t := r 2 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid101 : i < 101
          · have hx : i = 100 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 17) (x1 := 41) (x2 := 28) (negTwo (a := r 1 = r 2) (b := r 2 = r 8) (t := r 1 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 101 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 29) (x1 := 41) (x2 := 16) (negTwo (a := r 1 = r 8) (b := r 2 = r 8) (t := r 1 = r 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid105 : i < 105
      · by_cases mid103 : i < 103
        · have hx : i = 102 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 21) (x2 := 42) (negTwo (a := r 1 = r 3) (b := r 1 = r 4) (t := r 3 = r 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid104 : i < 104
          · have hx : i = 103 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 43) (x2 := 20) (negTwo (a := r 1 = r 3) (b := r 3 = r 4) (t := r 1 = r 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 104 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 21) (x1 := 43) (x2 := 18) (negTwo (a := r 1 = r 4) (b := r 3 = r 4) (t := r 1 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid106 : i < 106
        · have hx : i = 105 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 23) (x2 := 44) (negTwo (a := r 1 = r 3) (b := r 1 = r 5) (t := r 3 = r 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid107 : i < 107
          · have hx : i = 106 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 45) (x2 := 22) (negTwo (a := r 1 = r 3) (b := r 3 = r 5) (t := r 1 = r 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 107 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 23) (x1 := 45) (x2 := 18) (negTwo (a := r 1 = r 5) (b := r 3 = r 5) (t := r 1 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid114 : i < 114
    · by_cases mid111 : i < 111
      · by_cases mid109 : i < 109
        · have hx : i = 108 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 25) (x2 := 46) (negTwo (a := r 1 = r 3) (b := r 1 = r 6) (t := r 3 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid110 : i < 110
          · have hx : i = 109 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 47) (x2 := 24) (negTwo (a := r 1 = r 3) (b := r 3 = r 6) (t := r 1 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 110 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 25) (x1 := 47) (x2 := 18) (negTwo (a := r 1 = r 6) (b := r 3 = r 6) (t := r 1 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid112 : i < 112
        · have hx : i = 111 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 27) (x2 := 48) (negTwo (a := r 1 = r 3) (b := r 1 = r 7) (t := r 3 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid113 : i < 113
          · have hx : i = 112 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 49) (x2 := 26) (negTwo (a := r 1 = r 3) (b := r 3 = r 7) (t := r 1 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 113 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 27) (x1 := 49) (x2 := 18) (negTwo (a := r 1 = r 7) (b := r 3 = r 7) (t := r 1 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid117 : i < 117
      · by_cases mid115 : i < 115
        · have hx : i = 114 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 29) (x2 := 50) (negTwo (a := r 1 = r 3) (b := r 1 = r 8) (t := r 3 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid116 : i < 116
          · have hx : i = 115 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 19) (x1 := 51) (x2 := 28) (negTwo (a := r 1 = r 3) (b := r 3 = r 8) (t := r 1 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 116 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 29) (x1 := 51) (x2 := 18) (negTwo (a := r 1 = r 8) (b := r 3 = r 8) (t := r 1 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid118 : i < 118
        · have hx : i = 117 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 21) (x1 := 23) (x2 := 52) (negTwo (a := r 1 = r 4) (b := r 1 = r 5) (t := r 4 = r 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid119 : i < 119
          · have hx : i = 118 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 21) (x1 := 53) (x2 := 22) (negTwo (a := r 1 = r 4) (b := r 4 = r 5) (t := r 1 = r 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 119 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 23) (x1 := 53) (x2 := 20) (negTwo (a := r 1 = r 5) (b := r 4 = r 5) (t := r 1 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound120 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 120 ≤ i) (hi : i < 144) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid132 : i < 132
  · by_cases mid126 : i < 126
    · by_cases mid123 : i < 123
      · by_cases mid121 : i < 121
        · have hx : i = 120 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 21) (x1 := 25) (x2 := 54) (negTwo (a := r 1 = r 4) (b := r 1 = r 6) (t := r 4 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid122 : i < 122
          · have hx : i = 121 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 21) (x1 := 55) (x2 := 24) (negTwo (a := r 1 = r 4) (b := r 4 = r 6) (t := r 1 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 122 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 25) (x1 := 55) (x2 := 20) (negTwo (a := r 1 = r 6) (b := r 4 = r 6) (t := r 1 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid124 : i < 124
        · have hx : i = 123 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 21) (x1 := 27) (x2 := 56) (negTwo (a := r 1 = r 4) (b := r 1 = r 7) (t := r 4 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid125 : i < 125
          · have hx : i = 124 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 21) (x1 := 57) (x2 := 26) (negTwo (a := r 1 = r 4) (b := r 4 = r 7) (t := r 1 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 125 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 27) (x1 := 57) (x2 := 20) (negTwo (a := r 1 = r 7) (b := r 4 = r 7) (t := r 1 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid129 : i < 129
      · by_cases mid127 : i < 127
        · have hx : i = 126 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 21) (x1 := 29) (x2 := 58) (negTwo (a := r 1 = r 4) (b := r 1 = r 8) (t := r 4 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid128 : i < 128
          · have hx : i = 127 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 21) (x1 := 59) (x2 := 28) (negTwo (a := r 1 = r 4) (b := r 4 = r 8) (t := r 1 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 128 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 29) (x1 := 59) (x2 := 20) (negTwo (a := r 1 = r 8) (b := r 4 = r 8) (t := r 1 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid130 : i < 130
        · have hx : i = 129 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 23) (x1 := 25) (x2 := 60) (negTwo (a := r 1 = r 5) (b := r 1 = r 6) (t := r 5 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid131 : i < 131
          · have hx : i = 130 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 23) (x1 := 61) (x2 := 24) (negTwo (a := r 1 = r 5) (b := r 5 = r 6) (t := r 1 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 131 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 25) (x1 := 61) (x2 := 22) (negTwo (a := r 1 = r 6) (b := r 5 = r 6) (t := r 1 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid138 : i < 138
    · by_cases mid135 : i < 135
      · by_cases mid133 : i < 133
        · have hx : i = 132 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 23) (x1 := 27) (x2 := 62) (negTwo (a := r 1 = r 5) (b := r 1 = r 7) (t := r 5 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid134 : i < 134
          · have hx : i = 133 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 23) (x1 := 63) (x2 := 26) (negTwo (a := r 1 = r 5) (b := r 5 = r 7) (t := r 1 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 134 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 27) (x1 := 63) (x2 := 22) (negTwo (a := r 1 = r 7) (b := r 5 = r 7) (t := r 1 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid136 : i < 136
        · have hx : i = 135 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 23) (x1 := 29) (x2 := 64) (negTwo (a := r 1 = r 5) (b := r 1 = r 8) (t := r 5 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid137 : i < 137
          · have hx : i = 136 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 23) (x1 := 65) (x2 := 28) (negTwo (a := r 1 = r 5) (b := r 5 = r 8) (t := r 1 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 137 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 29) (x1 := 65) (x2 := 22) (negTwo (a := r 1 = r 8) (b := r 5 = r 8) (t := r 1 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid141 : i < 141
      · by_cases mid139 : i < 139
        · have hx : i = 138 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 25) (x1 := 27) (x2 := 66) (negTwo (a := r 1 = r 6) (b := r 1 = r 7) (t := r 6 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid140 : i < 140
          · have hx : i = 139 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 25) (x1 := 67) (x2 := 26) (negTwo (a := r 1 = r 6) (b := r 6 = r 7) (t := r 1 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 140 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 27) (x1 := 67) (x2 := 24) (negTwo (a := r 1 = r 7) (b := r 6 = r 7) (t := r 1 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid142 : i < 142
        · have hx : i = 141 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 25) (x1 := 29) (x2 := 68) (negTwo (a := r 1 = r 6) (b := r 1 = r 8) (t := r 6 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid143 : i < 143
          · have hx : i = 142 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 25) (x1 := 69) (x2 := 28) (negTwo (a := r 1 = r 6) (b := r 6 = r 8) (t := r 1 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 143 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 29) (x1 := 69) (x2 := 24) (negTwo (a := r 1 = r 8) (b := r 6 = r 8) (t := r 1 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound144 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 144 ≤ i) (hi : i < 168) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid156 : i < 156
  · by_cases mid150 : i < 150
    · by_cases mid147 : i < 147
      · by_cases mid145 : i < 145
        · have hx : i = 144 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 27) (x1 := 29) (x2 := 70) (negTwo (a := r 1 = r 7) (b := r 1 = r 8) (t := r 7 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid146 : i < 146
          · have hx : i = 145 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 27) (x1 := 71) (x2 := 28) (negTwo (a := r 1 = r 7) (b := r 7 = r 8) (t := r 1 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 146 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 29) (x1 := 71) (x2 := 26) (negTwo (a := r 1 = r 8) (b := r 7 = r 8) (t := r 1 = r 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid148 : i < 148
        · have hx : i = 147 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 31) (x1 := 33) (x2 := 42) (negTwo (a := r 2 = r 3) (b := r 2 = r 4) (t := r 3 = r 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid149 : i < 149
          · have hx : i = 148 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 31) (x1 := 43) (x2 := 32) (negTwo (a := r 2 = r 3) (b := r 3 = r 4) (t := r 2 = r 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 149 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 33) (x1 := 43) (x2 := 30) (negTwo (a := r 2 = r 4) (b := r 3 = r 4) (t := r 2 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid153 : i < 153
      · by_cases mid151 : i < 151
        · have hx : i = 150 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 31) (x1 := 35) (x2 := 44) (negTwo (a := r 2 = r 3) (b := r 2 = r 5) (t := r 3 = r 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid152 : i < 152
          · have hx : i = 151 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 31) (x1 := 45) (x2 := 34) (negTwo (a := r 2 = r 3) (b := r 3 = r 5) (t := r 2 = r 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 152 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 35) (x1 := 45) (x2 := 30) (negTwo (a := r 2 = r 5) (b := r 3 = r 5) (t := r 2 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid154 : i < 154
        · have hx : i = 153 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 31) (x1 := 37) (x2 := 46) (negTwo (a := r 2 = r 3) (b := r 2 = r 6) (t := r 3 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid155 : i < 155
          · have hx : i = 154 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 31) (x1 := 47) (x2 := 36) (negTwo (a := r 2 = r 3) (b := r 3 = r 6) (t := r 2 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 155 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 37) (x1 := 47) (x2 := 30) (negTwo (a := r 2 = r 6) (b := r 3 = r 6) (t := r 2 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid162 : i < 162
    · by_cases mid159 : i < 159
      · by_cases mid157 : i < 157
        · have hx : i = 156 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 31) (x1 := 39) (x2 := 48) (negTwo (a := r 2 = r 3) (b := r 2 = r 7) (t := r 3 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid158 : i < 158
          · have hx : i = 157 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 31) (x1 := 49) (x2 := 38) (negTwo (a := r 2 = r 3) (b := r 3 = r 7) (t := r 2 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 158 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 39) (x1 := 49) (x2 := 30) (negTwo (a := r 2 = r 7) (b := r 3 = r 7) (t := r 2 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid160 : i < 160
        · have hx : i = 159 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 31) (x1 := 41) (x2 := 50) (negTwo (a := r 2 = r 3) (b := r 2 = r 8) (t := r 3 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid161 : i < 161
          · have hx : i = 160 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 31) (x1 := 51) (x2 := 40) (negTwo (a := r 2 = r 3) (b := r 3 = r 8) (t := r 2 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 161 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 41) (x1 := 51) (x2 := 30) (negTwo (a := r 2 = r 8) (b := r 3 = r 8) (t := r 2 = r 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid165 : i < 165
      · by_cases mid163 : i < 163
        · have hx : i = 162 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 33) (x1 := 35) (x2 := 52) (negTwo (a := r 2 = r 4) (b := r 2 = r 5) (t := r 4 = r 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid164 : i < 164
          · have hx : i = 163 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 33) (x1 := 53) (x2 := 34) (negTwo (a := r 2 = r 4) (b := r 4 = r 5) (t := r 2 = r 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 164 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 35) (x1 := 53) (x2 := 32) (negTwo (a := r 2 = r 5) (b := r 4 = r 5) (t := r 2 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid166 : i < 166
        · have hx : i = 165 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 33) (x1 := 37) (x2 := 54) (negTwo (a := r 2 = r 4) (b := r 2 = r 6) (t := r 4 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid167 : i < 167
          · have hx : i = 166 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 33) (x1 := 55) (x2 := 36) (negTwo (a := r 2 = r 4) (b := r 4 = r 6) (t := r 2 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 167 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 37) (x1 := 55) (x2 := 32) (negTwo (a := r 2 = r 6) (b := r 4 = r 6) (t := r 2 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound168 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 168 ≤ i) (hi : i < 192) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid180 : i < 180
  · by_cases mid174 : i < 174
    · by_cases mid171 : i < 171
      · by_cases mid169 : i < 169
        · have hx : i = 168 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 33) (x1 := 39) (x2 := 56) (negTwo (a := r 2 = r 4) (b := r 2 = r 7) (t := r 4 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid170 : i < 170
          · have hx : i = 169 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 33) (x1 := 57) (x2 := 38) (negTwo (a := r 2 = r 4) (b := r 4 = r 7) (t := r 2 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 170 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 39) (x1 := 57) (x2 := 32) (negTwo (a := r 2 = r 7) (b := r 4 = r 7) (t := r 2 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid172 : i < 172
        · have hx : i = 171 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 33) (x1 := 41) (x2 := 58) (negTwo (a := r 2 = r 4) (b := r 2 = r 8) (t := r 4 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid173 : i < 173
          · have hx : i = 172 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 33) (x1 := 59) (x2 := 40) (negTwo (a := r 2 = r 4) (b := r 4 = r 8) (t := r 2 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 173 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 41) (x1 := 59) (x2 := 32) (negTwo (a := r 2 = r 8) (b := r 4 = r 8) (t := r 2 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid177 : i < 177
      · by_cases mid175 : i < 175
        · have hx : i = 174 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 35) (x1 := 37) (x2 := 60) (negTwo (a := r 2 = r 5) (b := r 2 = r 6) (t := r 5 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid176 : i < 176
          · have hx : i = 175 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 35) (x1 := 61) (x2 := 36) (negTwo (a := r 2 = r 5) (b := r 5 = r 6) (t := r 2 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 176 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 37) (x1 := 61) (x2 := 34) (negTwo (a := r 2 = r 6) (b := r 5 = r 6) (t := r 2 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid178 : i < 178
        · have hx : i = 177 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 35) (x1 := 39) (x2 := 62) (negTwo (a := r 2 = r 5) (b := r 2 = r 7) (t := r 5 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid179 : i < 179
          · have hx : i = 178 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 35) (x1 := 63) (x2 := 38) (negTwo (a := r 2 = r 5) (b := r 5 = r 7) (t := r 2 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 179 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 39) (x1 := 63) (x2 := 34) (negTwo (a := r 2 = r 7) (b := r 5 = r 7) (t := r 2 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid186 : i < 186
    · by_cases mid183 : i < 183
      · by_cases mid181 : i < 181
        · have hx : i = 180 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 35) (x1 := 41) (x2 := 64) (negTwo (a := r 2 = r 5) (b := r 2 = r 8) (t := r 5 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid182 : i < 182
          · have hx : i = 181 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 35) (x1 := 65) (x2 := 40) (negTwo (a := r 2 = r 5) (b := r 5 = r 8) (t := r 2 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 182 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 41) (x1 := 65) (x2 := 34) (negTwo (a := r 2 = r 8) (b := r 5 = r 8) (t := r 2 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid184 : i < 184
        · have hx : i = 183 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 37) (x1 := 39) (x2 := 66) (negTwo (a := r 2 = r 6) (b := r 2 = r 7) (t := r 6 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid185 : i < 185
          · have hx : i = 184 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 37) (x1 := 67) (x2 := 38) (negTwo (a := r 2 = r 6) (b := r 6 = r 7) (t := r 2 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 185 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 39) (x1 := 67) (x2 := 36) (negTwo (a := r 2 = r 7) (b := r 6 = r 7) (t := r 2 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid189 : i < 189
      · by_cases mid187 : i < 187
        · have hx : i = 186 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 37) (x1 := 41) (x2 := 68) (negTwo (a := r 2 = r 6) (b := r 2 = r 8) (t := r 6 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid188 : i < 188
          · have hx : i = 187 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 37) (x1 := 69) (x2 := 40) (negTwo (a := r 2 = r 6) (b := r 6 = r 8) (t := r 2 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 188 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 41) (x1 := 69) (x2 := 36) (negTwo (a := r 2 = r 8) (b := r 6 = r 8) (t := r 2 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid190 : i < 190
        · have hx : i = 189 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 39) (x1 := 41) (x2 := 70) (negTwo (a := r 2 = r 7) (b := r 2 = r 8) (t := r 7 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid191 : i < 191
          · have hx : i = 190 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 39) (x1 := 71) (x2 := 40) (negTwo (a := r 2 = r 7) (b := r 7 = r 8) (t := r 2 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 191 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 41) (x1 := 71) (x2 := 38) (negTwo (a := r 2 = r 8) (b := r 7 = r 8) (t := r 2 = r 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound192 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 192 ≤ i) (hi : i < 216) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid204 : i < 204
  · by_cases mid198 : i < 198
    · by_cases mid195 : i < 195
      · by_cases mid193 : i < 193
        · have hx : i = 192 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 43) (x1 := 45) (x2 := 52) (negTwo (a := r 3 = r 4) (b := r 3 = r 5) (t := r 4 = r 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid194 : i < 194
          · have hx : i = 193 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 43) (x1 := 53) (x2 := 44) (negTwo (a := r 3 = r 4) (b := r 4 = r 5) (t := r 3 = r 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 194 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 45) (x1 := 53) (x2 := 42) (negTwo (a := r 3 = r 5) (b := r 4 = r 5) (t := r 3 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid196 : i < 196
        · have hx : i = 195 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 43) (x1 := 47) (x2 := 54) (negTwo (a := r 3 = r 4) (b := r 3 = r 6) (t := r 4 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid197 : i < 197
          · have hx : i = 196 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 43) (x1 := 55) (x2 := 46) (negTwo (a := r 3 = r 4) (b := r 4 = r 6) (t := r 3 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 197 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 47) (x1 := 55) (x2 := 42) (negTwo (a := r 3 = r 6) (b := r 4 = r 6) (t := r 3 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid201 : i < 201
      · by_cases mid199 : i < 199
        · have hx : i = 198 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 43) (x1 := 49) (x2 := 56) (negTwo (a := r 3 = r 4) (b := r 3 = r 7) (t := r 4 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid200 : i < 200
          · have hx : i = 199 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 43) (x1 := 57) (x2 := 48) (negTwo (a := r 3 = r 4) (b := r 4 = r 7) (t := r 3 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 200 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 49) (x1 := 57) (x2 := 42) (negTwo (a := r 3 = r 7) (b := r 4 = r 7) (t := r 3 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid202 : i < 202
        · have hx : i = 201 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 43) (x1 := 51) (x2 := 58) (negTwo (a := r 3 = r 4) (b := r 3 = r 8) (t := r 4 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid203 : i < 203
          · have hx : i = 202 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 43) (x1 := 59) (x2 := 50) (negTwo (a := r 3 = r 4) (b := r 4 = r 8) (t := r 3 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 203 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 51) (x1 := 59) (x2 := 42) (negTwo (a := r 3 = r 8) (b := r 4 = r 8) (t := r 3 = r 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid210 : i < 210
    · by_cases mid207 : i < 207
      · by_cases mid205 : i < 205
        · have hx : i = 204 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 45) (x1 := 47) (x2 := 60) (negTwo (a := r 3 = r 5) (b := r 3 = r 6) (t := r 5 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid206 : i < 206
          · have hx : i = 205 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 45) (x1 := 61) (x2 := 46) (negTwo (a := r 3 = r 5) (b := r 5 = r 6) (t := r 3 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 206 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 47) (x1 := 61) (x2 := 44) (negTwo (a := r 3 = r 6) (b := r 5 = r 6) (t := r 3 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid208 : i < 208
        · have hx : i = 207 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 45) (x1 := 49) (x2 := 62) (negTwo (a := r 3 = r 5) (b := r 3 = r 7) (t := r 5 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid209 : i < 209
          · have hx : i = 208 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 45) (x1 := 63) (x2 := 48) (negTwo (a := r 3 = r 5) (b := r 5 = r 7) (t := r 3 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 209 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 49) (x1 := 63) (x2 := 44) (negTwo (a := r 3 = r 7) (b := r 5 = r 7) (t := r 3 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid213 : i < 213
      · by_cases mid211 : i < 211
        · have hx : i = 210 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 45) (x1 := 51) (x2 := 64) (negTwo (a := r 3 = r 5) (b := r 3 = r 8) (t := r 5 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid212 : i < 212
          · have hx : i = 211 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 45) (x1 := 65) (x2 := 50) (negTwo (a := r 3 = r 5) (b := r 5 = r 8) (t := r 3 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 212 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 51) (x1 := 65) (x2 := 44) (negTwo (a := r 3 = r 8) (b := r 5 = r 8) (t := r 3 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid214 : i < 214
        · have hx : i = 213 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 47) (x1 := 49) (x2 := 66) (negTwo (a := r 3 = r 6) (b := r 3 = r 7) (t := r 6 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid215 : i < 215
          · have hx : i = 214 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 47) (x1 := 67) (x2 := 48) (negTwo (a := r 3 = r 6) (b := r 6 = r 7) (t := r 3 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 215 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 49) (x1 := 67) (x2 := 46) (negTwo (a := r 3 = r 7) (b := r 6 = r 7) (t := r 3 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound216 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 216 ≤ i) (hi : i < 240) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid228 : i < 228
  · by_cases mid222 : i < 222
    · by_cases mid219 : i < 219
      · by_cases mid217 : i < 217
        · have hx : i = 216 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 47) (x1 := 51) (x2 := 68) (negTwo (a := r 3 = r 6) (b := r 3 = r 8) (t := r 6 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid218 : i < 218
          · have hx : i = 217 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 47) (x1 := 69) (x2 := 50) (negTwo (a := r 3 = r 6) (b := r 6 = r 8) (t := r 3 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 218 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 51) (x1 := 69) (x2 := 46) (negTwo (a := r 3 = r 8) (b := r 6 = r 8) (t := r 3 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid220 : i < 220
        · have hx : i = 219 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 49) (x1 := 51) (x2 := 70) (negTwo (a := r 3 = r 7) (b := r 3 = r 8) (t := r 7 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid221 : i < 221
          · have hx : i = 220 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 49) (x1 := 71) (x2 := 50) (negTwo (a := r 3 = r 7) (b := r 7 = r 8) (t := r 3 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 221 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 51) (x1 := 71) (x2 := 48) (negTwo (a := r 3 = r 8) (b := r 7 = r 8) (t := r 3 = r 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid225 : i < 225
      · by_cases mid223 : i < 223
        · have hx : i = 222 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 53) (x1 := 55) (x2 := 60) (negTwo (a := r 4 = r 5) (b := r 4 = r 6) (t := r 5 = r 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid224 : i < 224
          · have hx : i = 223 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 53) (x1 := 61) (x2 := 54) (negTwo (a := r 4 = r 5) (b := r 5 = r 6) (t := r 4 = r 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 224 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 55) (x1 := 61) (x2 := 52) (negTwo (a := r 4 = r 6) (b := r 5 = r 6) (t := r 4 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid226 : i < 226
        · have hx : i = 225 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 53) (x1 := 57) (x2 := 62) (negTwo (a := r 4 = r 5) (b := r 4 = r 7) (t := r 5 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid227 : i < 227
          · have hx : i = 226 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 53) (x1 := 63) (x2 := 56) (negTwo (a := r 4 = r 5) (b := r 5 = r 7) (t := r 4 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 227 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 57) (x1 := 63) (x2 := 52) (negTwo (a := r 4 = r 7) (b := r 5 = r 7) (t := r 4 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid234 : i < 234
    · by_cases mid231 : i < 231
      · by_cases mid229 : i < 229
        · have hx : i = 228 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 53) (x1 := 59) (x2 := 64) (negTwo (a := r 4 = r 5) (b := r 4 = r 8) (t := r 5 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid230 : i < 230
          · have hx : i = 229 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 53) (x1 := 65) (x2 := 58) (negTwo (a := r 4 = r 5) (b := r 5 = r 8) (t := r 4 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 230 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 59) (x1 := 65) (x2 := 52) (negTwo (a := r 4 = r 8) (b := r 5 = r 8) (t := r 4 = r 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid232 : i < 232
        · have hx : i = 231 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 55) (x1 := 57) (x2 := 66) (negTwo (a := r 4 = r 6) (b := r 4 = r 7) (t := r 6 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid233 : i < 233
          · have hx : i = 232 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 55) (x1 := 67) (x2 := 56) (negTwo (a := r 4 = r 6) (b := r 6 = r 7) (t := r 4 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 233 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 57) (x1 := 67) (x2 := 54) (negTwo (a := r 4 = r 7) (b := r 6 = r 7) (t := r 4 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid237 : i < 237
      · by_cases mid235 : i < 235
        · have hx : i = 234 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 55) (x1 := 59) (x2 := 68) (negTwo (a := r 4 = r 6) (b := r 4 = r 8) (t := r 6 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid236 : i < 236
          · have hx : i = 235 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 55) (x1 := 69) (x2 := 58) (negTwo (a := r 4 = r 6) (b := r 6 = r 8) (t := r 4 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 236 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 59) (x1 := 69) (x2 := 54) (negTwo (a := r 4 = r 8) (b := r 6 = r 8) (t := r 4 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid238 : i < 238
        · have hx : i = 237 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 57) (x1 := 59) (x2 := 70) (negTwo (a := r 4 = r 7) (b := r 4 = r 8) (t := r 7 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid239 : i < 239
          · have hx : i = 238 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 57) (x1 := 71) (x2 := 58) (negTwo (a := r 4 = r 7) (b := r 7 = r 8) (t := r 4 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 239 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 59) (x1 := 71) (x2 := 56) (negTwo (a := r 4 = r 8) (b := r 7 = r 8) (t := r 4 = r 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound240 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 240 ≤ i) (hi : i < 264) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid252 : i < 252
  · by_cases mid246 : i < 246
    · by_cases mid243 : i < 243
      · by_cases mid241 : i < 241
        · have hx : i = 240 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 61) (x1 := 63) (x2 := 66) (negTwo (a := r 5 = r 6) (b := r 5 = r 7) (t := r 6 = r 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid242 : i < 242
          · have hx : i = 241 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 61) (x1 := 67) (x2 := 62) (negTwo (a := r 5 = r 6) (b := r 6 = r 7) (t := r 5 = r 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 242 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 63) (x1 := 67) (x2 := 60) (negTwo (a := r 5 = r 7) (b := r 6 = r 7) (t := r 5 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid244 : i < 244
        · have hx : i = 243 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 61) (x1 := 65) (x2 := 68) (negTwo (a := r 5 = r 6) (b := r 5 = r 8) (t := r 6 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid245 : i < 245
          · have hx : i = 244 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 61) (x1 := 69) (x2 := 64) (negTwo (a := r 5 = r 6) (b := r 6 = r 8) (t := r 5 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 245 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 65) (x1 := 69) (x2 := 60) (negTwo (a := r 5 = r 8) (b := r 6 = r 8) (t := r 5 = r 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid249 : i < 249
      · by_cases mid247 : i < 247
        · have hx : i = 246 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 63) (x1 := 65) (x2 := 70) (negTwo (a := r 5 = r 7) (b := r 5 = r 8) (t := r 7 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid248 : i < 248
          · have hx : i = 247 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 63) (x1 := 71) (x2 := 64) (negTwo (a := r 5 = r 7) (b := r 7 = r 8) (t := r 5 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 248 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 65) (x1 := 71) (x2 := 62) (negTwo (a := r 5 = r 8) (b := r 7 = r 8) (t := r 5 = r 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid250 : i < 250
        · have hx : i = 249 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 67) (x1 := 69) (x2 := 70) (negTwo (a := r 6 = r 7) (b := r 6 = r 8) (t := r 7 = r 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid251 : i < 251
          · have hx : i = 250 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 67) (x1 := 71) (x2 := 68) (negTwo (a := r 6 = r 7) (b := r 7 = r 8) (t := r 6 = r 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 251 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 69) (x1 := 71) (x2 := 66) (negTwo (a := r 6 = r 8) (b := r 7 = r 8) (t := r 6 = r 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid258 : i < 258
    · by_cases mid255 : i < 255
      · by_cases mid253 : i < 253
        · have hx : i = 252 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 75) (x2 := 88) (negTwo (a := c 0 = c 1) (b := c 0 = c 2) (t := c 1 = c 2) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid254 : i < 254
          · have hx : i = 253 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 89) (x2 := 74) (negTwo (a := c 0 = c 1) (b := c 1 = c 2) (t := c 0 = c 2) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 254 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 89) (x2 := 72) (negTwo (a := c 0 = c 2) (b := c 1 = c 2) (t := c 0 = c 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid256 : i < 256
        · have hx : i = 255 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 77) (x2 := 90) (negTwo (a := c 0 = c 1) (b := c 0 = c 3) (t := c 1 = c 3) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid257 : i < 257
          · have hx : i = 256 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 91) (x2 := 76) (negTwo (a := c 0 = c 1) (b := c 1 = c 3) (t := c 0 = c 3) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 257 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 91) (x2 := 72) (negTwo (a := c 0 = c 3) (b := c 1 = c 3) (t := c 0 = c 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid261 : i < 261
      · by_cases mid259 : i < 259
        · have hx : i = 258 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 79) (x2 := 92) (negTwo (a := c 0 = c 1) (b := c 0 = c 4) (t := c 1 = c 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid260 : i < 260
          · have hx : i = 259 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 93) (x2 := 78) (negTwo (a := c 0 = c 1) (b := c 1 = c 4) (t := c 0 = c 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 260 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 93) (x2 := 72) (negTwo (a := c 0 = c 4) (b := c 1 = c 4) (t := c 0 = c 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid262 : i < 262
        · have hx : i = 261 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 81) (x2 := 94) (negTwo (a := c 0 = c 1) (b := c 0 = c 5) (t := c 1 = c 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid263 : i < 263
          · have hx : i = 262 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 95) (x2 := 80) (negTwo (a := c 0 = c 1) (b := c 1 = c 5) (t := c 0 = c 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 263 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 81) (x1 := 95) (x2 := 72) (negTwo (a := c 0 = c 5) (b := c 1 = c 5) (t := c 0 = c 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound264 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 264 ≤ i) (hi : i < 288) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid276 : i < 276
  · by_cases mid270 : i < 270
    · by_cases mid267 : i < 267
      · by_cases mid265 : i < 265
        · have hx : i = 264 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 83) (x2 := 96) (negTwo (a := c 0 = c 1) (b := c 0 = c 6) (t := c 1 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid266 : i < 266
          · have hx : i = 265 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 97) (x2 := 82) (negTwo (a := c 0 = c 1) (b := c 1 = c 6) (t := c 0 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 266 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 83) (x1 := 97) (x2 := 72) (negTwo (a := c 0 = c 6) (b := c 1 = c 6) (t := c 0 = c 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid268 : i < 268
        · have hx : i = 267 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 85) (x2 := 98) (negTwo (a := c 0 = c 1) (b := c 0 = c 7) (t := c 1 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid269 : i < 269
          · have hx : i = 268 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 99) (x2 := 84) (negTwo (a := c 0 = c 1) (b := c 1 = c 7) (t := c 0 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 269 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 85) (x1 := 99) (x2 := 72) (negTwo (a := c 0 = c 7) (b := c 1 = c 7) (t := c 0 = c 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid273 : i < 273
      · by_cases mid271 : i < 271
        · have hx : i = 270 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 87) (x2 := 100) (negTwo (a := c 0 = c 1) (b := c 0 = c 8) (t := c 1 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid272 : i < 272
          · have hx : i = 271 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 73) (x1 := 101) (x2 := 86) (negTwo (a := c 0 = c 1) (b := c 1 = c 8) (t := c 0 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 272 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 87) (x1 := 101) (x2 := 72) (negTwo (a := c 0 = c 8) (b := c 1 = c 8) (t := c 0 = c 1) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid274 : i < 274
        · have hx : i = 273 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 77) (x2 := 102) (negTwo (a := c 0 = c 2) (b := c 0 = c 3) (t := c 2 = c 3) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid275 : i < 275
          · have hx : i = 274 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 103) (x2 := 76) (negTwo (a := c 0 = c 2) (b := c 2 = c 3) (t := c 0 = c 3) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 275 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 103) (x2 := 74) (negTwo (a := c 0 = c 3) (b := c 2 = c 3) (t := c 0 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid282 : i < 282
    · by_cases mid279 : i < 279
      · by_cases mid277 : i < 277
        · have hx : i = 276 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 79) (x2 := 104) (negTwo (a := c 0 = c 2) (b := c 0 = c 4) (t := c 2 = c 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid278 : i < 278
          · have hx : i = 277 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 105) (x2 := 78) (negTwo (a := c 0 = c 2) (b := c 2 = c 4) (t := c 0 = c 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 278 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 105) (x2 := 74) (negTwo (a := c 0 = c 4) (b := c 2 = c 4) (t := c 0 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid280 : i < 280
        · have hx : i = 279 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 81) (x2 := 106) (negTwo (a := c 0 = c 2) (b := c 0 = c 5) (t := c 2 = c 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid281 : i < 281
          · have hx : i = 280 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 107) (x2 := 80) (negTwo (a := c 0 = c 2) (b := c 2 = c 5) (t := c 0 = c 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 281 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 81) (x1 := 107) (x2 := 74) (negTwo (a := c 0 = c 5) (b := c 2 = c 5) (t := c 0 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid285 : i < 285
      · by_cases mid283 : i < 283
        · have hx : i = 282 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 83) (x2 := 108) (negTwo (a := c 0 = c 2) (b := c 0 = c 6) (t := c 2 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid284 : i < 284
          · have hx : i = 283 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 109) (x2 := 82) (negTwo (a := c 0 = c 2) (b := c 2 = c 6) (t := c 0 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 284 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 83) (x1 := 109) (x2 := 74) (negTwo (a := c 0 = c 6) (b := c 2 = c 6) (t := c 0 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid286 : i < 286
        · have hx : i = 285 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 85) (x2 := 110) (negTwo (a := c 0 = c 2) (b := c 0 = c 7) (t := c 2 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid287 : i < 287
          · have hx : i = 286 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 111) (x2 := 84) (negTwo (a := c 0 = c 2) (b := c 2 = c 7) (t := c 0 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 287 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 85) (x1 := 111) (x2 := 74) (negTwo (a := c 0 = c 7) (b := c 2 = c 7) (t := c 0 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound288 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 288 ≤ i) (hi : i < 312) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid300 : i < 300
  · by_cases mid294 : i < 294
    · by_cases mid291 : i < 291
      · by_cases mid289 : i < 289
        · have hx : i = 288 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 87) (x2 := 112) (negTwo (a := c 0 = c 2) (b := c 0 = c 8) (t := c 2 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid290 : i < 290
          · have hx : i = 289 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 75) (x1 := 113) (x2 := 86) (negTwo (a := c 0 = c 2) (b := c 2 = c 8) (t := c 0 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 290 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 87) (x1 := 113) (x2 := 74) (negTwo (a := c 0 = c 8) (b := c 2 = c 8) (t := c 0 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid292 : i < 292
        · have hx : i = 291 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 79) (x2 := 114) (negTwo (a := c 0 = c 3) (b := c 0 = c 4) (t := c 3 = c 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid293 : i < 293
          · have hx : i = 292 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 115) (x2 := 78) (negTwo (a := c 0 = c 3) (b := c 3 = c 4) (t := c 0 = c 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 293 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 115) (x2 := 76) (negTwo (a := c 0 = c 4) (b := c 3 = c 4) (t := c 0 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid297 : i < 297
      · by_cases mid295 : i < 295
        · have hx : i = 294 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 81) (x2 := 116) (negTwo (a := c 0 = c 3) (b := c 0 = c 5) (t := c 3 = c 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid296 : i < 296
          · have hx : i = 295 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 117) (x2 := 80) (negTwo (a := c 0 = c 3) (b := c 3 = c 5) (t := c 0 = c 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 296 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 81) (x1 := 117) (x2 := 76) (negTwo (a := c 0 = c 5) (b := c 3 = c 5) (t := c 0 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid298 : i < 298
        · have hx : i = 297 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 83) (x2 := 118) (negTwo (a := c 0 = c 3) (b := c 0 = c 6) (t := c 3 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid299 : i < 299
          · have hx : i = 298 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 119) (x2 := 82) (negTwo (a := c 0 = c 3) (b := c 3 = c 6) (t := c 0 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 299 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 83) (x1 := 119) (x2 := 76) (negTwo (a := c 0 = c 6) (b := c 3 = c 6) (t := c 0 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid306 : i < 306
    · by_cases mid303 : i < 303
      · by_cases mid301 : i < 301
        · have hx : i = 300 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 85) (x2 := 120) (negTwo (a := c 0 = c 3) (b := c 0 = c 7) (t := c 3 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid302 : i < 302
          · have hx : i = 301 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 121) (x2 := 84) (negTwo (a := c 0 = c 3) (b := c 3 = c 7) (t := c 0 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 302 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 85) (x1 := 121) (x2 := 76) (negTwo (a := c 0 = c 7) (b := c 3 = c 7) (t := c 0 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid304 : i < 304
        · have hx : i = 303 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 87) (x2 := 122) (negTwo (a := c 0 = c 3) (b := c 0 = c 8) (t := c 3 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid305 : i < 305
          · have hx : i = 304 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 77) (x1 := 123) (x2 := 86) (negTwo (a := c 0 = c 3) (b := c 3 = c 8) (t := c 0 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 305 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 87) (x1 := 123) (x2 := 76) (negTwo (a := c 0 = c 8) (b := c 3 = c 8) (t := c 0 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid309 : i < 309
      · by_cases mid307 : i < 307
        · have hx : i = 306 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 81) (x2 := 124) (negTwo (a := c 0 = c 4) (b := c 0 = c 5) (t := c 4 = c 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid308 : i < 308
          · have hx : i = 307 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 125) (x2 := 80) (negTwo (a := c 0 = c 4) (b := c 4 = c 5) (t := c 0 = c 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 308 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 81) (x1 := 125) (x2 := 78) (negTwo (a := c 0 = c 5) (b := c 4 = c 5) (t := c 0 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid310 : i < 310
        · have hx : i = 309 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 83) (x2 := 126) (negTwo (a := c 0 = c 4) (b := c 0 = c 6) (t := c 4 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid311 : i < 311
          · have hx : i = 310 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 127) (x2 := 82) (negTwo (a := c 0 = c 4) (b := c 4 = c 6) (t := c 0 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 311 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 83) (x1 := 127) (x2 := 78) (negTwo (a := c 0 = c 6) (b := c 4 = c 6) (t := c 0 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound312 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 312 ≤ i) (hi : i < 336) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid324 : i < 324
  · by_cases mid318 : i < 318
    · by_cases mid315 : i < 315
      · by_cases mid313 : i < 313
        · have hx : i = 312 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 85) (x2 := 128) (negTwo (a := c 0 = c 4) (b := c 0 = c 7) (t := c 4 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid314 : i < 314
          · have hx : i = 313 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 129) (x2 := 84) (negTwo (a := c 0 = c 4) (b := c 4 = c 7) (t := c 0 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 314 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 85) (x1 := 129) (x2 := 78) (negTwo (a := c 0 = c 7) (b := c 4 = c 7) (t := c 0 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid316 : i < 316
        · have hx : i = 315 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 87) (x2 := 130) (negTwo (a := c 0 = c 4) (b := c 0 = c 8) (t := c 4 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid317 : i < 317
          · have hx : i = 316 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 79) (x1 := 131) (x2 := 86) (negTwo (a := c 0 = c 4) (b := c 4 = c 8) (t := c 0 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 317 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 87) (x1 := 131) (x2 := 78) (negTwo (a := c 0 = c 8) (b := c 4 = c 8) (t := c 0 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid321 : i < 321
      · by_cases mid319 : i < 319
        · have hx : i = 318 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 81) (x1 := 83) (x2 := 132) (negTwo (a := c 0 = c 5) (b := c 0 = c 6) (t := c 5 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid320 : i < 320
          · have hx : i = 319 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 81) (x1 := 133) (x2 := 82) (negTwo (a := c 0 = c 5) (b := c 5 = c 6) (t := c 0 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 320 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 83) (x1 := 133) (x2 := 80) (negTwo (a := c 0 = c 6) (b := c 5 = c 6) (t := c 0 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid322 : i < 322
        · have hx : i = 321 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 81) (x1 := 85) (x2 := 134) (negTwo (a := c 0 = c 5) (b := c 0 = c 7) (t := c 5 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid323 : i < 323
          · have hx : i = 322 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 81) (x1 := 135) (x2 := 84) (negTwo (a := c 0 = c 5) (b := c 5 = c 7) (t := c 0 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 323 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 85) (x1 := 135) (x2 := 80) (negTwo (a := c 0 = c 7) (b := c 5 = c 7) (t := c 0 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid330 : i < 330
    · by_cases mid327 : i < 327
      · by_cases mid325 : i < 325
        · have hx : i = 324 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 81) (x1 := 87) (x2 := 136) (negTwo (a := c 0 = c 5) (b := c 0 = c 8) (t := c 5 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid326 : i < 326
          · have hx : i = 325 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 81) (x1 := 137) (x2 := 86) (negTwo (a := c 0 = c 5) (b := c 5 = c 8) (t := c 0 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 326 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 87) (x1 := 137) (x2 := 80) (negTwo (a := c 0 = c 8) (b := c 5 = c 8) (t := c 0 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid328 : i < 328
        · have hx : i = 327 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 83) (x1 := 85) (x2 := 138) (negTwo (a := c 0 = c 6) (b := c 0 = c 7) (t := c 6 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid329 : i < 329
          · have hx : i = 328 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 83) (x1 := 139) (x2 := 84) (negTwo (a := c 0 = c 6) (b := c 6 = c 7) (t := c 0 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 329 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 85) (x1 := 139) (x2 := 82) (negTwo (a := c 0 = c 7) (b := c 6 = c 7) (t := c 0 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid333 : i < 333
      · by_cases mid331 : i < 331
        · have hx : i = 330 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 83) (x1 := 87) (x2 := 140) (negTwo (a := c 0 = c 6) (b := c 0 = c 8) (t := c 6 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid332 : i < 332
          · have hx : i = 331 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 83) (x1 := 141) (x2 := 86) (negTwo (a := c 0 = c 6) (b := c 6 = c 8) (t := c 0 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 332 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 87) (x1 := 141) (x2 := 82) (negTwo (a := c 0 = c 8) (b := c 6 = c 8) (t := c 0 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid334 : i < 334
        · have hx : i = 333 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 85) (x1 := 87) (x2 := 142) (negTwo (a := c 0 = c 7) (b := c 0 = c 8) (t := c 7 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid335 : i < 335
          · have hx : i = 334 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 85) (x1 := 143) (x2 := 86) (negTwo (a := c 0 = c 7) (b := c 7 = c 8) (t := c 0 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 335 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 87) (x1 := 143) (x2 := 84) (negTwo (a := c 0 = c 8) (b := c 7 = c 8) (t := c 0 = c 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound336 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 336 ≤ i) (hi : i < 360) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid348 : i < 348
  · by_cases mid342 : i < 342
    · by_cases mid339 : i < 339
      · by_cases mid337 : i < 337
        · have hx : i = 336 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 91) (x2 := 102) (negTwo (a := c 1 = c 2) (b := c 1 = c 3) (t := c 2 = c 3) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid338 : i < 338
          · have hx : i = 337 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 103) (x2 := 90) (negTwo (a := c 1 = c 2) (b := c 2 = c 3) (t := c 1 = c 3) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 338 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 103) (x2 := 88) (negTwo (a := c 1 = c 3) (b := c 2 = c 3) (t := c 1 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid340 : i < 340
        · have hx : i = 339 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 93) (x2 := 104) (negTwo (a := c 1 = c 2) (b := c 1 = c 4) (t := c 2 = c 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid341 : i < 341
          · have hx : i = 340 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 105) (x2 := 92) (negTwo (a := c 1 = c 2) (b := c 2 = c 4) (t := c 1 = c 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 341 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 93) (x1 := 105) (x2 := 88) (negTwo (a := c 1 = c 4) (b := c 2 = c 4) (t := c 1 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid345 : i < 345
      · by_cases mid343 : i < 343
        · have hx : i = 342 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 95) (x2 := 106) (negTwo (a := c 1 = c 2) (b := c 1 = c 5) (t := c 2 = c 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid344 : i < 344
          · have hx : i = 343 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 107) (x2 := 94) (negTwo (a := c 1 = c 2) (b := c 2 = c 5) (t := c 1 = c 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 344 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 95) (x1 := 107) (x2 := 88) (negTwo (a := c 1 = c 5) (b := c 2 = c 5) (t := c 1 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid346 : i < 346
        · have hx : i = 345 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 97) (x2 := 108) (negTwo (a := c 1 = c 2) (b := c 1 = c 6) (t := c 2 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid347 : i < 347
          · have hx : i = 346 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 109) (x2 := 96) (negTwo (a := c 1 = c 2) (b := c 2 = c 6) (t := c 1 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 347 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 97) (x1 := 109) (x2 := 88) (negTwo (a := c 1 = c 6) (b := c 2 = c 6) (t := c 1 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid354 : i < 354
    · by_cases mid351 : i < 351
      · by_cases mid349 : i < 349
        · have hx : i = 348 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 99) (x2 := 110) (negTwo (a := c 1 = c 2) (b := c 1 = c 7) (t := c 2 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid350 : i < 350
          · have hx : i = 349 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 111) (x2 := 98) (negTwo (a := c 1 = c 2) (b := c 2 = c 7) (t := c 1 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 350 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 99) (x1 := 111) (x2 := 88) (negTwo (a := c 1 = c 7) (b := c 2 = c 7) (t := c 1 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid352 : i < 352
        · have hx : i = 351 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 101) (x2 := 112) (negTwo (a := c 1 = c 2) (b := c 1 = c 8) (t := c 2 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid353 : i < 353
          · have hx : i = 352 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 89) (x1 := 113) (x2 := 100) (negTwo (a := c 1 = c 2) (b := c 2 = c 8) (t := c 1 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 353 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 101) (x1 := 113) (x2 := 88) (negTwo (a := c 1 = c 8) (b := c 2 = c 8) (t := c 1 = c 2) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid357 : i < 357
      · by_cases mid355 : i < 355
        · have hx : i = 354 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 93) (x2 := 114) (negTwo (a := c 1 = c 3) (b := c 1 = c 4) (t := c 3 = c 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid356 : i < 356
          · have hx : i = 355 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 115) (x2 := 92) (negTwo (a := c 1 = c 3) (b := c 3 = c 4) (t := c 1 = c 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 356 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 93) (x1 := 115) (x2 := 90) (negTwo (a := c 1 = c 4) (b := c 3 = c 4) (t := c 1 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid358 : i < 358
        · have hx : i = 357 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 95) (x2 := 116) (negTwo (a := c 1 = c 3) (b := c 1 = c 5) (t := c 3 = c 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid359 : i < 359
          · have hx : i = 358 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 117) (x2 := 94) (negTwo (a := c 1 = c 3) (b := c 3 = c 5) (t := c 1 = c 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 359 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 95) (x1 := 117) (x2 := 90) (negTwo (a := c 1 = c 5) (b := c 3 = c 5) (t := c 1 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound360 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 360 ≤ i) (hi : i < 384) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid372 : i < 372
  · by_cases mid366 : i < 366
    · by_cases mid363 : i < 363
      · by_cases mid361 : i < 361
        · have hx : i = 360 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 97) (x2 := 118) (negTwo (a := c 1 = c 3) (b := c 1 = c 6) (t := c 3 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid362 : i < 362
          · have hx : i = 361 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 119) (x2 := 96) (negTwo (a := c 1 = c 3) (b := c 3 = c 6) (t := c 1 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 362 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 97) (x1 := 119) (x2 := 90) (negTwo (a := c 1 = c 6) (b := c 3 = c 6) (t := c 1 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid364 : i < 364
        · have hx : i = 363 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 99) (x2 := 120) (negTwo (a := c 1 = c 3) (b := c 1 = c 7) (t := c 3 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid365 : i < 365
          · have hx : i = 364 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 121) (x2 := 98) (negTwo (a := c 1 = c 3) (b := c 3 = c 7) (t := c 1 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 365 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 99) (x1 := 121) (x2 := 90) (negTwo (a := c 1 = c 7) (b := c 3 = c 7) (t := c 1 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid369 : i < 369
      · by_cases mid367 : i < 367
        · have hx : i = 366 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 101) (x2 := 122) (negTwo (a := c 1 = c 3) (b := c 1 = c 8) (t := c 3 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid368 : i < 368
          · have hx : i = 367 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 91) (x1 := 123) (x2 := 100) (negTwo (a := c 1 = c 3) (b := c 3 = c 8) (t := c 1 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 368 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 101) (x1 := 123) (x2 := 90) (negTwo (a := c 1 = c 8) (b := c 3 = c 8) (t := c 1 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid370 : i < 370
        · have hx : i = 369 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 93) (x1 := 95) (x2 := 124) (negTwo (a := c 1 = c 4) (b := c 1 = c 5) (t := c 4 = c 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid371 : i < 371
          · have hx : i = 370 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 93) (x1 := 125) (x2 := 94) (negTwo (a := c 1 = c 4) (b := c 4 = c 5) (t := c 1 = c 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 371 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 95) (x1 := 125) (x2 := 92) (negTwo (a := c 1 = c 5) (b := c 4 = c 5) (t := c 1 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid378 : i < 378
    · by_cases mid375 : i < 375
      · by_cases mid373 : i < 373
        · have hx : i = 372 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 93) (x1 := 97) (x2 := 126) (negTwo (a := c 1 = c 4) (b := c 1 = c 6) (t := c 4 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid374 : i < 374
          · have hx : i = 373 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 93) (x1 := 127) (x2 := 96) (negTwo (a := c 1 = c 4) (b := c 4 = c 6) (t := c 1 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 374 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 97) (x1 := 127) (x2 := 92) (negTwo (a := c 1 = c 6) (b := c 4 = c 6) (t := c 1 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid376 : i < 376
        · have hx : i = 375 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 93) (x1 := 99) (x2 := 128) (negTwo (a := c 1 = c 4) (b := c 1 = c 7) (t := c 4 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid377 : i < 377
          · have hx : i = 376 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 93) (x1 := 129) (x2 := 98) (negTwo (a := c 1 = c 4) (b := c 4 = c 7) (t := c 1 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 377 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 99) (x1 := 129) (x2 := 92) (negTwo (a := c 1 = c 7) (b := c 4 = c 7) (t := c 1 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid381 : i < 381
      · by_cases mid379 : i < 379
        · have hx : i = 378 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 93) (x1 := 101) (x2 := 130) (negTwo (a := c 1 = c 4) (b := c 1 = c 8) (t := c 4 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid380 : i < 380
          · have hx : i = 379 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 93) (x1 := 131) (x2 := 100) (negTwo (a := c 1 = c 4) (b := c 4 = c 8) (t := c 1 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 380 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 101) (x1 := 131) (x2 := 92) (negTwo (a := c 1 = c 8) (b := c 4 = c 8) (t := c 1 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid382 : i < 382
        · have hx : i = 381 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 95) (x1 := 97) (x2 := 132) (negTwo (a := c 1 = c 5) (b := c 1 = c 6) (t := c 5 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid383 : i < 383
          · have hx : i = 382 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 95) (x1 := 133) (x2 := 96) (negTwo (a := c 1 = c 5) (b := c 5 = c 6) (t := c 1 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 383 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 97) (x1 := 133) (x2 := 94) (negTwo (a := c 1 = c 6) (b := c 5 = c 6) (t := c 1 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound384 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 384 ≤ i) (hi : i < 408) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid396 : i < 396
  · by_cases mid390 : i < 390
    · by_cases mid387 : i < 387
      · by_cases mid385 : i < 385
        · have hx : i = 384 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 95) (x1 := 99) (x2 := 134) (negTwo (a := c 1 = c 5) (b := c 1 = c 7) (t := c 5 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid386 : i < 386
          · have hx : i = 385 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 95) (x1 := 135) (x2 := 98) (negTwo (a := c 1 = c 5) (b := c 5 = c 7) (t := c 1 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 386 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 99) (x1 := 135) (x2 := 94) (negTwo (a := c 1 = c 7) (b := c 5 = c 7) (t := c 1 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid388 : i < 388
        · have hx : i = 387 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 95) (x1 := 101) (x2 := 136) (negTwo (a := c 1 = c 5) (b := c 1 = c 8) (t := c 5 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid389 : i < 389
          · have hx : i = 388 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 95) (x1 := 137) (x2 := 100) (negTwo (a := c 1 = c 5) (b := c 5 = c 8) (t := c 1 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 389 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 101) (x1 := 137) (x2 := 94) (negTwo (a := c 1 = c 8) (b := c 5 = c 8) (t := c 1 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid393 : i < 393
      · by_cases mid391 : i < 391
        · have hx : i = 390 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 97) (x1 := 99) (x2 := 138) (negTwo (a := c 1 = c 6) (b := c 1 = c 7) (t := c 6 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid392 : i < 392
          · have hx : i = 391 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 97) (x1 := 139) (x2 := 98) (negTwo (a := c 1 = c 6) (b := c 6 = c 7) (t := c 1 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 392 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 99) (x1 := 139) (x2 := 96) (negTwo (a := c 1 = c 7) (b := c 6 = c 7) (t := c 1 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid394 : i < 394
        · have hx : i = 393 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 97) (x1 := 101) (x2 := 140) (negTwo (a := c 1 = c 6) (b := c 1 = c 8) (t := c 6 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid395 : i < 395
          · have hx : i = 394 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 97) (x1 := 141) (x2 := 100) (negTwo (a := c 1 = c 6) (b := c 6 = c 8) (t := c 1 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 395 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 101) (x1 := 141) (x2 := 96) (negTwo (a := c 1 = c 8) (b := c 6 = c 8) (t := c 1 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid402 : i < 402
    · by_cases mid399 : i < 399
      · by_cases mid397 : i < 397
        · have hx : i = 396 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 99) (x1 := 101) (x2 := 142) (negTwo (a := c 1 = c 7) (b := c 1 = c 8) (t := c 7 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid398 : i < 398
          · have hx : i = 397 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 99) (x1 := 143) (x2 := 100) (negTwo (a := c 1 = c 7) (b := c 7 = c 8) (t := c 1 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 398 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 101) (x1 := 143) (x2 := 98) (negTwo (a := c 1 = c 8) (b := c 7 = c 8) (t := c 1 = c 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid400 : i < 400
        · have hx : i = 399 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 103) (x1 := 105) (x2 := 114) (negTwo (a := c 2 = c 3) (b := c 2 = c 4) (t := c 3 = c 4) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid401 : i < 401
          · have hx : i = 400 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 103) (x1 := 115) (x2 := 104) (negTwo (a := c 2 = c 3) (b := c 3 = c 4) (t := c 2 = c 4) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 401 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 105) (x1 := 115) (x2 := 102) (negTwo (a := c 2 = c 4) (b := c 3 = c 4) (t := c 2 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid405 : i < 405
      · by_cases mid403 : i < 403
        · have hx : i = 402 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 103) (x1 := 107) (x2 := 116) (negTwo (a := c 2 = c 3) (b := c 2 = c 5) (t := c 3 = c 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid404 : i < 404
          · have hx : i = 403 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 103) (x1 := 117) (x2 := 106) (negTwo (a := c 2 = c 3) (b := c 3 = c 5) (t := c 2 = c 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 404 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 107) (x1 := 117) (x2 := 102) (negTwo (a := c 2 = c 5) (b := c 3 = c 5) (t := c 2 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid406 : i < 406
        · have hx : i = 405 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 103) (x1 := 109) (x2 := 118) (negTwo (a := c 2 = c 3) (b := c 2 = c 6) (t := c 3 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid407 : i < 407
          · have hx : i = 406 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 103) (x1 := 119) (x2 := 108) (negTwo (a := c 2 = c 3) (b := c 3 = c 6) (t := c 2 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 407 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 109) (x1 := 119) (x2 := 102) (negTwo (a := c 2 = c 6) (b := c 3 = c 6) (t := c 2 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound408 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 408 ≤ i) (hi : i < 432) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid420 : i < 420
  · by_cases mid414 : i < 414
    · by_cases mid411 : i < 411
      · by_cases mid409 : i < 409
        · have hx : i = 408 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 103) (x1 := 111) (x2 := 120) (negTwo (a := c 2 = c 3) (b := c 2 = c 7) (t := c 3 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid410 : i < 410
          · have hx : i = 409 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 103) (x1 := 121) (x2 := 110) (negTwo (a := c 2 = c 3) (b := c 3 = c 7) (t := c 2 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 410 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 111) (x1 := 121) (x2 := 102) (negTwo (a := c 2 = c 7) (b := c 3 = c 7) (t := c 2 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid412 : i < 412
        · have hx : i = 411 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 103) (x1 := 113) (x2 := 122) (negTwo (a := c 2 = c 3) (b := c 2 = c 8) (t := c 3 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid413 : i < 413
          · have hx : i = 412 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 103) (x1 := 123) (x2 := 112) (negTwo (a := c 2 = c 3) (b := c 3 = c 8) (t := c 2 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 413 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 113) (x1 := 123) (x2 := 102) (negTwo (a := c 2 = c 8) (b := c 3 = c 8) (t := c 2 = c 3) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid417 : i < 417
      · by_cases mid415 : i < 415
        · have hx : i = 414 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 105) (x1 := 107) (x2 := 124) (negTwo (a := c 2 = c 4) (b := c 2 = c 5) (t := c 4 = c 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid416 : i < 416
          · have hx : i = 415 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 105) (x1 := 125) (x2 := 106) (negTwo (a := c 2 = c 4) (b := c 4 = c 5) (t := c 2 = c 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 416 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 107) (x1 := 125) (x2 := 104) (negTwo (a := c 2 = c 5) (b := c 4 = c 5) (t := c 2 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid418 : i < 418
        · have hx : i = 417 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 105) (x1 := 109) (x2 := 126) (negTwo (a := c 2 = c 4) (b := c 2 = c 6) (t := c 4 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid419 : i < 419
          · have hx : i = 418 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 105) (x1 := 127) (x2 := 108) (negTwo (a := c 2 = c 4) (b := c 4 = c 6) (t := c 2 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 419 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 109) (x1 := 127) (x2 := 104) (negTwo (a := c 2 = c 6) (b := c 4 = c 6) (t := c 2 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid426 : i < 426
    · by_cases mid423 : i < 423
      · by_cases mid421 : i < 421
        · have hx : i = 420 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 105) (x1 := 111) (x2 := 128) (negTwo (a := c 2 = c 4) (b := c 2 = c 7) (t := c 4 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid422 : i < 422
          · have hx : i = 421 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 105) (x1 := 129) (x2 := 110) (negTwo (a := c 2 = c 4) (b := c 4 = c 7) (t := c 2 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 422 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 111) (x1 := 129) (x2 := 104) (negTwo (a := c 2 = c 7) (b := c 4 = c 7) (t := c 2 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid424 : i < 424
        · have hx : i = 423 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 105) (x1 := 113) (x2 := 130) (negTwo (a := c 2 = c 4) (b := c 2 = c 8) (t := c 4 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid425 : i < 425
          · have hx : i = 424 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 105) (x1 := 131) (x2 := 112) (negTwo (a := c 2 = c 4) (b := c 4 = c 8) (t := c 2 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 425 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 113) (x1 := 131) (x2 := 104) (negTwo (a := c 2 = c 8) (b := c 4 = c 8) (t := c 2 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid429 : i < 429
      · by_cases mid427 : i < 427
        · have hx : i = 426 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 107) (x1 := 109) (x2 := 132) (negTwo (a := c 2 = c 5) (b := c 2 = c 6) (t := c 5 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid428 : i < 428
          · have hx : i = 427 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 107) (x1 := 133) (x2 := 108) (negTwo (a := c 2 = c 5) (b := c 5 = c 6) (t := c 2 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 428 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 109) (x1 := 133) (x2 := 106) (negTwo (a := c 2 = c 6) (b := c 5 = c 6) (t := c 2 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid430 : i < 430
        · have hx : i = 429 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 107) (x1 := 111) (x2 := 134) (negTwo (a := c 2 = c 5) (b := c 2 = c 7) (t := c 5 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid431 : i < 431
          · have hx : i = 430 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 107) (x1 := 135) (x2 := 110) (negTwo (a := c 2 = c 5) (b := c 5 = c 7) (t := c 2 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 431 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 111) (x1 := 135) (x2 := 106) (negTwo (a := c 2 = c 7) (b := c 5 = c 7) (t := c 2 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound432 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 432 ≤ i) (hi : i < 456) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid444 : i < 444
  · by_cases mid438 : i < 438
    · by_cases mid435 : i < 435
      · by_cases mid433 : i < 433
        · have hx : i = 432 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 107) (x1 := 113) (x2 := 136) (negTwo (a := c 2 = c 5) (b := c 2 = c 8) (t := c 5 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid434 : i < 434
          · have hx : i = 433 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 107) (x1 := 137) (x2 := 112) (negTwo (a := c 2 = c 5) (b := c 5 = c 8) (t := c 2 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 434 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 113) (x1 := 137) (x2 := 106) (negTwo (a := c 2 = c 8) (b := c 5 = c 8) (t := c 2 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid436 : i < 436
        · have hx : i = 435 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 109) (x1 := 111) (x2 := 138) (negTwo (a := c 2 = c 6) (b := c 2 = c 7) (t := c 6 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid437 : i < 437
          · have hx : i = 436 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 109) (x1 := 139) (x2 := 110) (negTwo (a := c 2 = c 6) (b := c 6 = c 7) (t := c 2 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 437 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 111) (x1 := 139) (x2 := 108) (negTwo (a := c 2 = c 7) (b := c 6 = c 7) (t := c 2 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid441 : i < 441
      · by_cases mid439 : i < 439
        · have hx : i = 438 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 109) (x1 := 113) (x2 := 140) (negTwo (a := c 2 = c 6) (b := c 2 = c 8) (t := c 6 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid440 : i < 440
          · have hx : i = 439 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 109) (x1 := 141) (x2 := 112) (negTwo (a := c 2 = c 6) (b := c 6 = c 8) (t := c 2 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 440 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 113) (x1 := 141) (x2 := 108) (negTwo (a := c 2 = c 8) (b := c 6 = c 8) (t := c 2 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid442 : i < 442
        · have hx : i = 441 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 111) (x1 := 113) (x2 := 142) (negTwo (a := c 2 = c 7) (b := c 2 = c 8) (t := c 7 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid443 : i < 443
          · have hx : i = 442 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 111) (x1 := 143) (x2 := 112) (negTwo (a := c 2 = c 7) (b := c 7 = c 8) (t := c 2 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 443 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 113) (x1 := 143) (x2 := 110) (negTwo (a := c 2 = c 8) (b := c 7 = c 8) (t := c 2 = c 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid450 : i < 450
    · by_cases mid447 : i < 447
      · by_cases mid445 : i < 445
        · have hx : i = 444 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 115) (x1 := 117) (x2 := 124) (negTwo (a := c 3 = c 4) (b := c 3 = c 5) (t := c 4 = c 5) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid446 : i < 446
          · have hx : i = 445 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 115) (x1 := 125) (x2 := 116) (negTwo (a := c 3 = c 4) (b := c 4 = c 5) (t := c 3 = c 5) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 446 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 117) (x1 := 125) (x2 := 114) (negTwo (a := c 3 = c 5) (b := c 4 = c 5) (t := c 3 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid448 : i < 448
        · have hx : i = 447 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 115) (x1 := 119) (x2 := 126) (negTwo (a := c 3 = c 4) (b := c 3 = c 6) (t := c 4 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid449 : i < 449
          · have hx : i = 448 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 115) (x1 := 127) (x2 := 118) (negTwo (a := c 3 = c 4) (b := c 4 = c 6) (t := c 3 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 449 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 119) (x1 := 127) (x2 := 114) (negTwo (a := c 3 = c 6) (b := c 4 = c 6) (t := c 3 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid453 : i < 453
      · by_cases mid451 : i < 451
        · have hx : i = 450 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 115) (x1 := 121) (x2 := 128) (negTwo (a := c 3 = c 4) (b := c 3 = c 7) (t := c 4 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid452 : i < 452
          · have hx : i = 451 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 115) (x1 := 129) (x2 := 120) (negTwo (a := c 3 = c 4) (b := c 4 = c 7) (t := c 3 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 452 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 121) (x1 := 129) (x2 := 114) (negTwo (a := c 3 = c 7) (b := c 4 = c 7) (t := c 3 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid454 : i < 454
        · have hx : i = 453 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 115) (x1 := 123) (x2 := 130) (negTwo (a := c 3 = c 4) (b := c 3 = c 8) (t := c 4 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid455 : i < 455
          · have hx : i = 454 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 115) (x1 := 131) (x2 := 122) (negTwo (a := c 3 = c 4) (b := c 4 = c 8) (t := c 3 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 455 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 123) (x1 := 131) (x2 := 114) (negTwo (a := c 3 = c 8) (b := c 4 = c 8) (t := c 3 = c 4) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound456 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 456 ≤ i) (hi : i < 480) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid468 : i < 468
  · by_cases mid462 : i < 462
    · by_cases mid459 : i < 459
      · by_cases mid457 : i < 457
        · have hx : i = 456 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 117) (x1 := 119) (x2 := 132) (negTwo (a := c 3 = c 5) (b := c 3 = c 6) (t := c 5 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid458 : i < 458
          · have hx : i = 457 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 117) (x1 := 133) (x2 := 118) (negTwo (a := c 3 = c 5) (b := c 5 = c 6) (t := c 3 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 458 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 119) (x1 := 133) (x2 := 116) (negTwo (a := c 3 = c 6) (b := c 5 = c 6) (t := c 3 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid460 : i < 460
        · have hx : i = 459 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 117) (x1 := 121) (x2 := 134) (negTwo (a := c 3 = c 5) (b := c 3 = c 7) (t := c 5 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid461 : i < 461
          · have hx : i = 460 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 117) (x1 := 135) (x2 := 120) (negTwo (a := c 3 = c 5) (b := c 5 = c 7) (t := c 3 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 461 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 121) (x1 := 135) (x2 := 116) (negTwo (a := c 3 = c 7) (b := c 5 = c 7) (t := c 3 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid465 : i < 465
      · by_cases mid463 : i < 463
        · have hx : i = 462 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 117) (x1 := 123) (x2 := 136) (negTwo (a := c 3 = c 5) (b := c 3 = c 8) (t := c 5 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid464 : i < 464
          · have hx : i = 463 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 117) (x1 := 137) (x2 := 122) (negTwo (a := c 3 = c 5) (b := c 5 = c 8) (t := c 3 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 464 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 123) (x1 := 137) (x2 := 116) (negTwo (a := c 3 = c 8) (b := c 5 = c 8) (t := c 3 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid466 : i < 466
        · have hx : i = 465 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 119) (x1 := 121) (x2 := 138) (negTwo (a := c 3 = c 6) (b := c 3 = c 7) (t := c 6 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid467 : i < 467
          · have hx : i = 466 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 119) (x1 := 139) (x2 := 120) (negTwo (a := c 3 = c 6) (b := c 6 = c 7) (t := c 3 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 467 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 121) (x1 := 139) (x2 := 118) (negTwo (a := c 3 = c 7) (b := c 6 = c 7) (t := c 3 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid474 : i < 474
    · by_cases mid471 : i < 471
      · by_cases mid469 : i < 469
        · have hx : i = 468 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 119) (x1 := 123) (x2 := 140) (negTwo (a := c 3 = c 6) (b := c 3 = c 8) (t := c 6 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid470 : i < 470
          · have hx : i = 469 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 119) (x1 := 141) (x2 := 122) (negTwo (a := c 3 = c 6) (b := c 6 = c 8) (t := c 3 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 470 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 123) (x1 := 141) (x2 := 118) (negTwo (a := c 3 = c 8) (b := c 6 = c 8) (t := c 3 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid472 : i < 472
        · have hx : i = 471 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 121) (x1 := 123) (x2 := 142) (negTwo (a := c 3 = c 7) (b := c 3 = c 8) (t := c 7 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid473 : i < 473
          · have hx : i = 472 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 121) (x1 := 143) (x2 := 122) (negTwo (a := c 3 = c 7) (b := c 7 = c 8) (t := c 3 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 473 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 123) (x1 := 143) (x2 := 120) (negTwo (a := c 3 = c 8) (b := c 7 = c 8) (t := c 3 = c 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid477 : i < 477
      · by_cases mid475 : i < 475
        · have hx : i = 474 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 125) (x1 := 127) (x2 := 132) (negTwo (a := c 4 = c 5) (b := c 4 = c 6) (t := c 5 = c 6) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid476 : i < 476
          · have hx : i = 475 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 125) (x1 := 133) (x2 := 126) (negTwo (a := c 4 = c 5) (b := c 5 = c 6) (t := c 4 = c 6) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 476 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 127) (x1 := 133) (x2 := 124) (negTwo (a := c 4 = c 6) (b := c 5 = c 6) (t := c 4 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid478 : i < 478
        · have hx : i = 477 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 125) (x1 := 129) (x2 := 134) (negTwo (a := c 4 = c 5) (b := c 4 = c 7) (t := c 5 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid479 : i < 479
          · have hx : i = 478 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 125) (x1 := 135) (x2 := 128) (negTwo (a := c 4 = c 5) (b := c 5 = c 7) (t := c 4 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 479 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 129) (x1 := 135) (x2 := 124) (negTwo (a := c 4 = c 7) (b := c 5 = c 7) (t := c 4 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound480 (r : Nat → R) (c : Nat → C)
    (i : Nat) (lo : 480 ≤ i) (hi : i < 504) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid492 : i < 492
  · by_cases mid486 : i < 486
    · by_cases mid483 : i < 483
      · by_cases mid481 : i < 481
        · have hx : i = 480 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 125) (x1 := 131) (x2 := 136) (negTwo (a := c 4 = c 5) (b := c 4 = c 8) (t := c 5 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid482 : i < 482
          · have hx : i = 481 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 125) (x1 := 137) (x2 := 130) (negTwo (a := c 4 = c 5) (b := c 5 = c 8) (t := c 4 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 482 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 131) (x1 := 137) (x2 := 124) (negTwo (a := c 4 = c 8) (b := c 5 = c 8) (t := c 4 = c 5) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid484 : i < 484
        · have hx : i = 483 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 127) (x1 := 129) (x2 := 138) (negTwo (a := c 4 = c 6) (b := c 4 = c 7) (t := c 6 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid485 : i < 485
          · have hx : i = 484 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 127) (x1 := 139) (x2 := 128) (negTwo (a := c 4 = c 6) (b := c 6 = c 7) (t := c 4 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 485 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 129) (x1 := 139) (x2 := 126) (negTwo (a := c 4 = c 7) (b := c 6 = c 7) (t := c 4 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid489 : i < 489
      · by_cases mid487 : i < 487
        · have hx : i = 486 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 127) (x1 := 131) (x2 := 140) (negTwo (a := c 4 = c 6) (b := c 4 = c 8) (t := c 6 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid488 : i < 488
          · have hx : i = 487 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 127) (x1 := 141) (x2 := 130) (negTwo (a := c 4 = c 6) (b := c 6 = c 8) (t := c 4 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 488 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 131) (x1 := 141) (x2 := 126) (negTwo (a := c 4 = c 8) (b := c 6 = c 8) (t := c 4 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid490 : i < 490
        · have hx : i = 489 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 129) (x1 := 131) (x2 := 142) (negTwo (a := c 4 = c 7) (b := c 4 = c 8) (t := c 7 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid491 : i < 491
          · have hx : i = 490 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 129) (x1 := 143) (x2 := 130) (negTwo (a := c 4 = c 7) (b := c 7 = c 8) (t := c 4 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 491 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 131) (x1 := 143) (x2 := 128) (negTwo (a := c 4 = c 8) (b := c 7 = c 8) (t := c 4 = c 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
  · by_cases mid498 : i < 498
    · by_cases mid495 : i < 495
      · by_cases mid493 : i < 493
        · have hx : i = 492 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 133) (x1 := 135) (x2 := 138) (negTwo (a := c 5 = c 6) (b := c 5 = c 7) (t := c 6 = c 7) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid494 : i < 494
          · have hx : i = 493 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 133) (x1 := 139) (x2 := 134) (negTwo (a := c 5 = c 6) (b := c 6 = c 7) (t := c 5 = c 7) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 494 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 135) (x1 := 139) (x2 := 132) (negTwo (a := c 5 = c 7) (b := c 6 = c 7) (t := c 5 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid496 : i < 496
        · have hx : i = 495 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 133) (x1 := 137) (x2 := 140) (negTwo (a := c 5 = c 6) (b := c 5 = c 8) (t := c 6 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid497 : i < 497
          · have hx : i = 496 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 133) (x1 := 141) (x2 := 136) (negTwo (a := c 5 = c 6) (b := c 6 = c 8) (t := c 5 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 497 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 137) (x1 := 141) (x2 := 132) (negTwo (a := c 5 = c 8) (b := c 6 = c 8) (t := c 5 = c 6) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
    · by_cases mid501 : i < 501
      · by_cases mid499 : i < 499
        · have hx : i = 498 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 135) (x1 := 137) (x2 := 142) (negTwo (a := c 5 = c 7) (b := c 5 = c 8) (t := c 7 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid500 : i < 500
          · have hx : i = 499 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 135) (x1 := 143) (x2 := 136) (negTwo (a := c 5 = c 7) (b := c 7 = c 8) (t := c 5 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 500 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 137) (x1 := 143) (x2 := 134) (negTwo (a := c 5 = c 8) (b := c 7 = c 8) (t := c 5 = c 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))
      · by_cases mid502 : i < 502
        · have hx : i = 501 := by omega
          subst i
          exact sat3 (p := interp (atom r c)) (x0 := 139) (x1 := 141) (x2 := 142) (negTwo (a := c 6 = c 7) (b := c 6 = c 8) (t := c 7 = c 8) (fun h₁ h₂ => Eq.trans (Eq.symm h₁) h₂))
        · by_cases mid503 : i < 503
          · have hx : i = 502 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 139) (x1 := 143) (x2 := 140) (negTwo (a := c 6 = c 7) (b := c 7 = c 8) (t := c 6 = c 8) (fun h₁ h₂ => Eq.trans h₁ h₂))
          · have hx : i = 503 := by omega
            subst i
            exact sat3 (p := interp (atom r c)) (x0 := 141) (x1 := 143) (x2 := 138) (negTwo (a := c 6 = c 8) (b := c 7 = c 8) (t := c 6 = c 7) (fun h₁ h₂ => Eq.trans h₁ (Eq.symm h₂)))

private theorem sound504 (r : Nat → R) (c : Nat → C) (h0 : Matching r c 0) (h1 : Matching r c 1) (h2 : Matching r c 2) (h01 : ¬ Contained r c 0 1)
    (i : Nat) (lo : 504 ≤ i) (hi : i < 528) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid516 : i < 516
  · by_cases mid510 : i < 510
    · by_cases mid507 : i < 507
      · by_cases mid505 : i < 505
        · have hx : i = 504 := by omega
          subst i
          exact sat1 (p := interp (atom r c)) (x0 := 1) (h0.1.1)
        · by_cases mid506 : i < 506
          · have hx : i = 505 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 3) (h0.2.1.1)
          · have hx : i = 506 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 17) (h0.2.2.1)
      · by_cases mid508 : i < 508
        · have hx : i = 507 := by omega
          subst i
          exact sat1 (p := interp (atom r c)) (x0 := 43) (h1.1.1)
        · by_cases mid509 : i < 509
          · have hx : i = 508 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 45) (h1.2.1.1)
          · have hx : i = 509 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 53) (h1.2.2.1)
    · by_cases mid513 : i < 513
      · by_cases mid511 : i < 511
        · have hx : i = 510 := by omega
          subst i
          exact sat1 (p := interp (atom r c)) (x0 := 67) (h2.1.1)
        · by_cases mid512 : i < 512
          · have hx : i = 511 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 69) (h2.2.1.1)
          · have hx : i = 512 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 71) (h2.2.2.1)
      · by_cases mid514 : i < 514
        · have hx : i = 513 := by omega
          subst i
          exact sat1 (p := interp (atom r c)) (x0 := 73) (h0.1.2)
        · by_cases mid515 : i < 515
          · have hx : i = 514 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 75) (h0.2.1.2)
          · have hx : i = 515 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 89) (h0.2.2.2)
  · by_cases mid522 : i < 522
    · by_cases mid519 : i < 519
      · by_cases mid517 : i < 517
        · have hx : i = 516 := by omega
          subst i
          exact sat1 (p := interp (atom r c)) (x0 := 115) (h1.1.2)
        · by_cases mid518 : i < 518
          · have hx : i = 517 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 117) (h1.2.1.2)
          · have hx : i = 518 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 125) (h1.2.2.2)
      · by_cases mid520 : i < 520
        · have hx : i = 519 := by omega
          subst i
          exact sat1 (p := interp (atom r c)) (x0 := 139) (h2.1.2)
        · by_cases mid521 : i < 521
          · have hx : i = 520 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 141) (h2.2.1.2)
          · have hx : i = 521 := by omega
            subst i
            exact sat1 (p := interp (atom r c)) (x0 := 143) (h2.2.2.2)
    · by_cases mid525 : i < 525
      · by_cases mid523 : i < 523
        · have hx : i = 522 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 5) (x1 := 77) (x2 := 21) (x3 := 93) (x4 := 35) (x5 := 107) (negSix (a := r 0 = r 3) (b := c 0 = c 3) (c := r 1 = r 4) (d := c 1 = c 4) (e := r 2 = r 5) (f := c 2 = c 5) (fun u0 v0 u1 v1 u2 v2 => h01 ⟨Or.inl ⟨u0, v0⟩, Or.inr (Or.inl ⟨u1, v1⟩), Or.inr (Or.inr ⟨u2, v2⟩)⟩))
        · by_cases mid524 : i < 524
          · have hx : i = 523 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 5) (x1 := 77) (x2 := 23) (x3 := 95) (x4 := 33) (x5 := 105) (negSix (a := r 0 = r 3) (b := c 0 = c 3) (c := r 1 = r 5) (d := c 1 = c 5) (e := r 2 = r 4) (f := c 2 = c 4) (fun u0 v0 u1 v1 u2 v2 => h01 ⟨Or.inl ⟨u0, v0⟩, Or.inr (Or.inr ⟨u1, v1⟩), Or.inr (Or.inl ⟨u2, v2⟩)⟩))
          · have hx : i = 524 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 7) (x1 := 79) (x2 := 19) (x3 := 91) (x4 := 35) (x5 := 107) (negSix (a := r 0 = r 4) (b := c 0 = c 4) (c := r 1 = r 3) (d := c 1 = c 3) (e := r 2 = r 5) (f := c 2 = c 5) (fun u0 v0 u1 v1 u2 v2 => h01 ⟨Or.inr (Or.inl ⟨u0, v0⟩), Or.inl ⟨u1, v1⟩, Or.inr (Or.inr ⟨u2, v2⟩)⟩))
      · by_cases mid526 : i < 526
        · have hx : i = 525 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 7) (x1 := 79) (x2 := 23) (x3 := 95) (x4 := 31) (x5 := 103) (negSix (a := r 0 = r 4) (b := c 0 = c 4) (c := r 1 = r 5) (d := c 1 = c 5) (e := r 2 = r 3) (f := c 2 = c 3) (fun u0 v0 u1 v1 u2 v2 => h01 ⟨Or.inr (Or.inl ⟨u0, v0⟩), Or.inr (Or.inr ⟨u1, v1⟩), Or.inl ⟨u2, v2⟩⟩))
        · by_cases mid527 : i < 527
          · have hx : i = 526 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 9) (x1 := 81) (x2 := 19) (x3 := 91) (x4 := 33) (x5 := 105) (negSix (a := r 0 = r 5) (b := c 0 = c 5) (c := r 1 = r 3) (d := c 1 = c 3) (e := r 2 = r 4) (f := c 2 = c 4) (fun u0 v0 u1 v1 u2 v2 => h01 ⟨Or.inr (Or.inr ⟨u0, v0⟩), Or.inl ⟨u1, v1⟩, Or.inr (Or.inl ⟨u2, v2⟩)⟩))
          · have hx : i = 527 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 9) (x1 := 81) (x2 := 21) (x3 := 93) (x4 := 31) (x5 := 103) (negSix (a := r 0 = r 5) (b := c 0 = c 5) (c := r 1 = r 4) (d := c 1 = c 4) (e := r 2 = r 3) (f := c 2 = c 3) (fun u0 v0 u1 v1 u2 v2 => h01 ⟨Or.inr (Or.inr ⟨u0, v0⟩), Or.inr (Or.inl ⟨u1, v1⟩), Or.inl ⟨u2, v2⟩⟩))

private theorem sound528 (r : Nat → R) (c : Nat → C) (h02 : ¬ Contained r c 0 2) (h12 : ¬ Contained r c 1 2) (hn : ¬ Rainbow r c)
    (i : Nat) (lo : 528 ≤ i) (hi : i < 552) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid540 : i < 540
  · by_cases mid534 : i < 534
    · by_cases mid531 : i < 531
      · by_cases mid529 : i < 529
        · have hx : i = 528 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 11) (x1 := 83) (x2 := 27) (x3 := 99) (x4 := 41) (x5 := 113) (negSix (a := r 0 = r 6) (b := c 0 = c 6) (c := r 1 = r 7) (d := c 1 = c 7) (e := r 2 = r 8) (f := c 2 = c 8) (fun u0 v0 u1 v1 u2 v2 => h02 ⟨Or.inl ⟨u0, v0⟩, Or.inr (Or.inl ⟨u1, v1⟩), Or.inr (Or.inr ⟨u2, v2⟩)⟩))
        · by_cases mid530 : i < 530
          · have hx : i = 529 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 11) (x1 := 83) (x2 := 29) (x3 := 101) (x4 := 39) (x5 := 111) (negSix (a := r 0 = r 6) (b := c 0 = c 6) (c := r 1 = r 8) (d := c 1 = c 8) (e := r 2 = r 7) (f := c 2 = c 7) (fun u0 v0 u1 v1 u2 v2 => h02 ⟨Or.inl ⟨u0, v0⟩, Or.inr (Or.inr ⟨u1, v1⟩), Or.inr (Or.inl ⟨u2, v2⟩)⟩))
          · have hx : i = 530 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 13) (x1 := 85) (x2 := 25) (x3 := 97) (x4 := 41) (x5 := 113) (negSix (a := r 0 = r 7) (b := c 0 = c 7) (c := r 1 = r 6) (d := c 1 = c 6) (e := r 2 = r 8) (f := c 2 = c 8) (fun u0 v0 u1 v1 u2 v2 => h02 ⟨Or.inr (Or.inl ⟨u0, v0⟩), Or.inl ⟨u1, v1⟩, Or.inr (Or.inr ⟨u2, v2⟩)⟩))
      · by_cases mid532 : i < 532
        · have hx : i = 531 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 13) (x1 := 85) (x2 := 29) (x3 := 101) (x4 := 37) (x5 := 109) (negSix (a := r 0 = r 7) (b := c 0 = c 7) (c := r 1 = r 8) (d := c 1 = c 8) (e := r 2 = r 6) (f := c 2 = c 6) (fun u0 v0 u1 v1 u2 v2 => h02 ⟨Or.inr (Or.inl ⟨u0, v0⟩), Or.inr (Or.inr ⟨u1, v1⟩), Or.inl ⟨u2, v2⟩⟩))
        · by_cases mid533 : i < 533
          · have hx : i = 532 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 15) (x1 := 87) (x2 := 25) (x3 := 97) (x4 := 39) (x5 := 111) (negSix (a := r 0 = r 8) (b := c 0 = c 8) (c := r 1 = r 6) (d := c 1 = c 6) (e := r 2 = r 7) (f := c 2 = c 7) (fun u0 v0 u1 v1 u2 v2 => h02 ⟨Or.inr (Or.inr ⟨u0, v0⟩), Or.inl ⟨u1, v1⟩, Or.inr (Or.inl ⟨u2, v2⟩)⟩))
          · have hx : i = 533 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 15) (x1 := 87) (x2 := 27) (x3 := 99) (x4 := 37) (x5 := 109) (negSix (a := r 0 = r 8) (b := c 0 = c 8) (c := r 1 = r 7) (d := c 1 = c 7) (e := r 2 = r 6) (f := c 2 = c 6) (fun u0 v0 u1 v1 u2 v2 => h02 ⟨Or.inr (Or.inr ⟨u0, v0⟩), Or.inr (Or.inl ⟨u1, v1⟩), Or.inl ⟨u2, v2⟩⟩))
    · by_cases mid537 : i < 537
      · by_cases mid535 : i < 535
        · have hx : i = 534 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 47) (x1 := 119) (x2 := 57) (x3 := 129) (x4 := 65) (x5 := 137) (negSix (a := r 3 = r 6) (b := c 3 = c 6) (c := r 4 = r 7) (d := c 4 = c 7) (e := r 5 = r 8) (f := c 5 = c 8) (fun u0 v0 u1 v1 u2 v2 => h12 ⟨Or.inl ⟨u0, v0⟩, Or.inr (Or.inl ⟨u1, v1⟩), Or.inr (Or.inr ⟨u2, v2⟩)⟩))
        · by_cases mid536 : i < 536
          · have hx : i = 535 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 47) (x1 := 119) (x2 := 59) (x3 := 131) (x4 := 63) (x5 := 135) (negSix (a := r 3 = r 6) (b := c 3 = c 6) (c := r 4 = r 8) (d := c 4 = c 8) (e := r 5 = r 7) (f := c 5 = c 7) (fun u0 v0 u1 v1 u2 v2 => h12 ⟨Or.inl ⟨u0, v0⟩, Or.inr (Or.inr ⟨u1, v1⟩), Or.inr (Or.inl ⟨u2, v2⟩)⟩))
          · have hx : i = 536 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 49) (x1 := 121) (x2 := 55) (x3 := 127) (x4 := 65) (x5 := 137) (negSix (a := r 3 = r 7) (b := c 3 = c 7) (c := r 4 = r 6) (d := c 4 = c 6) (e := r 5 = r 8) (f := c 5 = c 8) (fun u0 v0 u1 v1 u2 v2 => h12 ⟨Or.inr (Or.inl ⟨u0, v0⟩), Or.inl ⟨u1, v1⟩, Or.inr (Or.inr ⟨u2, v2⟩)⟩))
      · by_cases mid538 : i < 538
        · have hx : i = 537 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 49) (x1 := 121) (x2 := 59) (x3 := 131) (x4 := 61) (x5 := 133) (negSix (a := r 3 = r 7) (b := c 3 = c 7) (c := r 4 = r 8) (d := c 4 = c 8) (e := r 5 = r 6) (f := c 5 = c 6) (fun u0 v0 u1 v1 u2 v2 => h12 ⟨Or.inr (Or.inl ⟨u0, v0⟩), Or.inr (Or.inr ⟨u1, v1⟩), Or.inl ⟨u2, v2⟩⟩))
        · by_cases mid539 : i < 539
          · have hx : i = 538 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 51) (x1 := 123) (x2 := 55) (x3 := 127) (x4 := 63) (x5 := 135) (negSix (a := r 3 = r 8) (b := c 3 = c 8) (c := r 4 = r 6) (d := c 4 = c 6) (e := r 5 = r 7) (f := c 5 = c 7) (fun u0 v0 u1 v1 u2 v2 => h12 ⟨Or.inr (Or.inr ⟨u0, v0⟩), Or.inl ⟨u1, v1⟩, Or.inr (Or.inl ⟨u2, v2⟩)⟩))
          · have hx : i = 539 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 51) (x1 := 123) (x2 := 57) (x3 := 129) (x4 := 61) (x5 := 133) (negSix (a := r 3 = r 8) (b := c 3 = c 8) (c := r 4 = r 7) (d := c 4 = c 7) (e := r 5 = r 6) (f := c 5 = c 6) (fun u0 v0 u1 v1 u2 v2 => h12 ⟨Or.inr (Or.inr ⟨u0, v0⟩), Or.inr (Or.inl ⟨u1, v1⟩), Or.inl ⟨u2, v2⟩⟩))
  · by_cases mid546 : i < 546
    · by_cases mid543 : i < 543
      · by_cases mid541 : i < 541
        · have hx : i = 540 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 4) (x1 := 76) (x2 := 10) (x3 := 82) (x4 := 46) (x5 := 118) (collision r c 0 0 0 hn)
        · by_cases mid542 : i < 542
          · have hx : i = 541 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 4) (x1 := 76) (x2 := 12) (x3 := 84) (x4 := 48) (x5 := 120) (collision r c 0 0 1 hn)
          · have hx : i = 542 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 4) (x1 := 76) (x2 := 14) (x3 := 86) (x4 := 50) (x5 := 122) (collision r c 0 0 2 hn)
      · by_cases mid544 : i < 544
        · have hx : i = 543 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 6) (x1 := 78) (x2 := 10) (x3 := 82) (x4 := 54) (x5 := 126) (collision r c 0 1 0 hn)
        · by_cases mid545 : i < 545
          · have hx : i = 544 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 6) (x1 := 78) (x2 := 12) (x3 := 84) (x4 := 56) (x5 := 128) (collision r c 0 1 1 hn)
          · have hx : i = 545 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 6) (x1 := 78) (x2 := 14) (x3 := 86) (x4 := 58) (x5 := 130) (collision r c 0 1 2 hn)
    · by_cases mid549 : i < 549
      · by_cases mid547 : i < 547
        · have hx : i = 546 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 8) (x1 := 80) (x2 := 10) (x3 := 82) (x4 := 60) (x5 := 132) (collision r c 0 2 0 hn)
        · by_cases mid548 : i < 548
          · have hx : i = 547 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 8) (x1 := 80) (x2 := 12) (x3 := 84) (x4 := 62) (x5 := 134) (collision r c 0 2 1 hn)
          · have hx : i = 548 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 8) (x1 := 80) (x2 := 14) (x3 := 86) (x4 := 64) (x5 := 136) (collision r c 0 2 2 hn)
      · by_cases mid550 : i < 550
        · have hx : i = 549 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 18) (x1 := 90) (x2 := 24) (x3 := 96) (x4 := 46) (x5 := 118) (collision r c 1 0 0 hn)
        · by_cases mid551 : i < 551
          · have hx : i = 550 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 18) (x1 := 90) (x2 := 26) (x3 := 98) (x4 := 48) (x5 := 120) (collision r c 1 0 1 hn)
          · have hx : i = 551 := by omega
            subst i
            exact sat6 (p := interp (atom r c)) (x0 := 18) (x1 := 90) (x2 := 28) (x3 := 100) (x4 := 50) (x5 := 122) (collision r c 1 0 2 hn)

private theorem sound552 (r : Nat → R) (c : Nat → C) (hn : ¬ Rainbow r c)
    (i : Nat) (lo : 552 ≤ i) (hi : i < 567) : W93Rup.Satisfied (interp (atom r c)) (db i) := by
  by_cases mid559 : i < 559
  · by_cases mid555 : i < 555
    · by_cases mid553 : i < 553
      · have hx : i = 552 := by omega
        subst i
        exact sat6 (p := interp (atom r c)) (x0 := 20) (x1 := 92) (x2 := 24) (x3 := 96) (x4 := 54) (x5 := 126) (collision r c 1 1 0 hn)
      · by_cases mid554 : i < 554
        · have hx : i = 553 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 20) (x1 := 92) (x2 := 26) (x3 := 98) (x4 := 56) (x5 := 128) (collision r c 1 1 1 hn)
        · have hx : i = 554 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 20) (x1 := 92) (x2 := 28) (x3 := 100) (x4 := 58) (x5 := 130) (collision r c 1 1 2 hn)
    · by_cases mid557 : i < 557
      · by_cases mid556 : i < 556
        · have hx : i = 555 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 22) (x1 := 94) (x2 := 24) (x3 := 96) (x4 := 60) (x5 := 132) (collision r c 1 2 0 hn)
        · have hx : i = 556 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 22) (x1 := 94) (x2 := 26) (x3 := 98) (x4 := 62) (x5 := 134) (collision r c 1 2 1 hn)
      · by_cases mid558 : i < 558
        · have hx : i = 557 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 22) (x1 := 94) (x2 := 28) (x3 := 100) (x4 := 64) (x5 := 136) (collision r c 1 2 2 hn)
        · have hx : i = 558 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 30) (x1 := 102) (x2 := 36) (x3 := 108) (x4 := 46) (x5 := 118) (collision r c 2 0 0 hn)
  · by_cases mid563 : i < 563
    · by_cases mid561 : i < 561
      · by_cases mid560 : i < 560
        · have hx : i = 559 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 30) (x1 := 102) (x2 := 38) (x3 := 110) (x4 := 48) (x5 := 120) (collision r c 2 0 1 hn)
        · have hx : i = 560 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 30) (x1 := 102) (x2 := 40) (x3 := 112) (x4 := 50) (x5 := 122) (collision r c 2 0 2 hn)
      · by_cases mid562 : i < 562
        · have hx : i = 561 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 32) (x1 := 104) (x2 := 36) (x3 := 108) (x4 := 54) (x5 := 126) (collision r c 2 1 0 hn)
        · have hx : i = 562 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 32) (x1 := 104) (x2 := 38) (x3 := 110) (x4 := 56) (x5 := 128) (collision r c 2 1 1 hn)
    · by_cases mid565 : i < 565
      · by_cases mid564 : i < 564
        · have hx : i = 563 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 32) (x1 := 104) (x2 := 40) (x3 := 112) (x4 := 58) (x5 := 130) (collision r c 2 1 2 hn)
        · have hx : i = 564 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 34) (x1 := 106) (x2 := 36) (x3 := 108) (x4 := 60) (x5 := 132) (collision r c 2 2 0 hn)
      · by_cases mid566 : i < 566
        · have hx : i = 565 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 34) (x1 := 106) (x2 := 38) (x3 := 110) (x4 := 62) (x5 := 134) (collision r c 2 2 1 hn)
        · have hx : i = 566 := by omega
          subst i
          exact sat6 (p := interp (atom r c)) (x0 := 34) (x1 := 106) (x2 := 40) (x3 := 112) (x4 := 64) (x5 := 136) (collision r c 2 2 2 hn)

/-- Three pairwise distinct three-edge bipartite matchings admit a rainbow matching.
    Blocks 0, 1 and 2 are the first, second and third groups of three labeled edges. -/
theorem rainbow_of_three_matchings (r : Nat → R) (c : Nat → C)
    (h0 : Matching r c 0) (h1 : Matching r c 1) (h2 : Matching r c 2)
    (h01 : ¬ Contained r c 0 1) (h02 : ¬ Contained r c 0 2) (h12 : ¬ Contained r c 1 2) : Rainbow r c := by
  classical
  apply Classical.byContradiction
  intro hn
  apply Certificate.unsat (interp (atom r c)) (opposite_sound (atom r c))
  intro i hi
  by_cases m288 : i < 288
  · by_cases m144 : i < 144
    · by_cases m72 : i < 72
      · by_cases m24 : i < 24
        · exact sound0 r c i (by omega) (by omega)
        · by_cases m48 : i < 48
          · exact sound24 r c i (by omega) (by omega)
          · exact sound48 r c i (by omega) (by omega)
      · by_cases m96 : i < 96
        · exact sound72 r c i (by omega) (by omega)
        · by_cases m120 : i < 120
          · exact sound96 r c i (by omega) (by omega)
          · exact sound120 r c i (by omega) (by omega)
    · by_cases m216 : i < 216
      · by_cases m168 : i < 168
        · exact sound144 r c i (by omega) (by omega)
        · by_cases m192 : i < 192
          · exact sound168 r c i (by omega) (by omega)
          · exact sound192 r c i (by omega) (by omega)
      · by_cases m240 : i < 240
        · exact sound216 r c i (by omega) (by omega)
        · by_cases m264 : i < 264
          · exact sound240 r c i (by omega) (by omega)
          · exact sound264 r c i (by omega) (by omega)
  · by_cases m432 : i < 432
    · by_cases m360 : i < 360
      · by_cases m312 : i < 312
        · exact sound288 r c i (by omega) (by omega)
        · by_cases m336 : i < 336
          · exact sound312 r c i (by omega) (by omega)
          · exact sound336 r c i (by omega) (by omega)
      · by_cases m384 : i < 384
        · exact sound360 r c i (by omega) (by omega)
        · by_cases m408 : i < 408
          · exact sound384 r c i (by omega) (by omega)
          · exact sound408 r c i (by omega) (by omega)
    · by_cases m504 : i < 504
      · by_cases m456 : i < 456
        · exact sound432 r c i (by omega) (by omega)
        · by_cases m480 : i < 480
          · exact sound456 r c i (by omega) (by omega)
          · exact sound480 r c i (by omega) (by omega)
      · by_cases m528 : i < 528
        · exact sound504 r c h0 h1 h2 h01 i (by omega) (by omega)
        · by_cases m552 : i < 552
          · exact sound528 r c h02 h12 hn i (by omega) (by omega)
          · exact sound552 r c hn i (by omega) (by omega)

/-- Four-bit endpoint labels are a direct finite specialization. -/
theorem rainbow_of_three_matchings_bv4 (r c : Nat → BitVec 4)
    (h0 : Matching r c 0) (h1 : Matching r c 1) (h2 : Matching r c 2)
    (h01 : ¬ Contained r c 0 1) (h02 : ¬ Contained r c 0 2) (h12 : ¬ Contained r c 1 2) :
    Rainbow r c := rainbow_of_three_matchings r c h0 h1 h2 h01 h02 h12

#print axioms rainbow_of_three_matchings
#print axioms rainbow_of_three_matchings_bv4
end ThreeMatching
