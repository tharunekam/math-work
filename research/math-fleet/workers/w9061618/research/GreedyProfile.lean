prelude
import Init.Classical
import Init.Omega

namespace DenseSidon.Greedy

def Sidon (P : Nat → Prop) : Prop :=
  ∀ a b c d, P a → P b → P c → P d → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def Obstructs (P : Nat → Prop) (x : Nat) : Prop :=
  ∃ a, P a ∧ ∃ b, P b ∧ ∃ c, P c ∧ x+a=b+c

def stage : Nat → Nat → Prop
  | 0 => fun _ => False
  | n+1 => fun a => stage n a ∨ (a=n+1 ∧ ¬Obstructs (stage n) (n+1))

theorem occurs_below {a n : Nat} (ha : stage n a) : 0 < a ∧ a ≤ n := by
  induction n with
  | zero => exact False.elim ha
  | succ n ih =>
    cases ha with
    | inl h => have := ih h; omega
    | inr h => omega

theorem persists {i j a : Nat} (h : i ≤ j) (ha : stage i a) : stage j a := by
  induction h with
  | refl => exact ha
  | step _ ih => exact Or.inl ih

private theorem extend {P : Nat → Prop} (hs : Sidon P) (x : Nat)
    (above : ∀ y, P y → y < x) (fresh : ¬Obstructs P x) :
    Sidon (fun y => P y ∨ y=x) := by
  intro a b c d ha hb hc hd eq
  cases ha with
  | inl aold =>
    cases hb with
    | inl bold =>
      cases hc with
      | inl cold =>
        cases hd with
        | inl dold => exact hs _ _ _ _ aold bold cold dold eq
        | inr dx => exact False.elim (fresh ⟨c,cold,a,aold,b,bold,by omega⟩)
      | inr cx =>
        cases hd with
        | inl dold => exact False.elim (fresh ⟨d,dold,a,aold,b,bold,by omega⟩)
        | inr dx => have := above a aold; have := above b bold; omega
    | inr bx =>
      cases hc with
      | inl cold =>
        cases hd with
        | inl dold => exact False.elim (fresh ⟨a,aold,c,cold,d,dold,by omega⟩)
        | inr dx => exact Or.inl ⟨by omega, by omega⟩
      | inr cx => exact Or.inr ⟨by omega,by omega⟩
  | inr ax =>
    cases hb with
    | inl bold =>
      cases hc with
      | inl cold =>
        cases hd with
        | inl dold => exact False.elim (fresh ⟨b,bold,c,cold,d,dold,by omega⟩)
        | inr dx => exact Or.inr ⟨by omega,by omega⟩
      | inr cx => exact Or.inl ⟨by omega,by omega⟩
    | inr bx =>
      cases hc with
      | inl cold =>
        cases hd with
        | inl dold => have := above c cold; have := above d dold; omega
        | inr dx => exact Or.inr ⟨by omega,by omega⟩
      | inr cx => exact Or.inl ⟨by omega,by omega⟩

theorem stage_sidon (n : Nat) : Sidon (stage n) := by
  induction n with
  | zero => intro _ _ _ _ h; exact False.elim h
  | succ n ih =>
    intro a b c d ha hb hc hd eq
    by_cases h : Obstructs (stage n) (n+1)
    · have old {y : Nat} (hy : stage (n+1) y) : stage n y :=
        hy.elim id (fun p => False.elim (p.2 h))
      exact ih _ _ _ _ (old ha) (old hb) (old hc) (old hd) eq
    · have newOrOld {y : Nat} (hy : stage (n+1) y) : stage n y ∨ y=n+1 :=
        hy.elim Or.inl (fun p => Or.inr p.1)
      exact extend ih (n+1) (fun _ hy => by have := occurs_below hy; omega) h
        a b c d (newOrOld ha) (newOrOld hb) (newOrOld hc) (newOrOld hd) eq

def union (x : Nat) : Prop := ∃ n, stage n x

theorem union_sidon : Sidon union := by
  intro a b c d ha hb hc hd eq
  obtain ⟨i, ia⟩ := ha
  obtain ⟨j, jb⟩ := hb
  obtain ⟨k, kc⟩ := hc
  obtain ⟨l, ld⟩ := hd
  let m := i+j+k+l
  exact stage_sidon m _ _ _ _ (persists (by dsimp [m]; omega) ia)
    (persists (by dsimp [m]; omega) jb) (persists (by dsimp [m]; omega) kc)
    (persists (by dsimp [m]; omega) ld) eq

theorem covers (n : Nat) : Obstructs (stage (n+1)) (n+1) := by
  by_cases h : Obstructs (stage n) (n+1)
  · obtain ⟨a,ha,b,hb,c,hc,e⟩ := h
    exact ⟨a,Or.inl ha,b,Or.inl hb,c,Or.inl hc,e⟩
  · have inside : stage (n+1) (n+1) := Or.inr ⟨rfl,h⟩
    exact ⟨n+1,inside,n+1,inside,n+1,inside,rfl⟩

theorem union_unbounded (M : Nat) : ∃ x, M < x ∧ union x := by
  obtain ⟨a,ha,b,hb,c,hc,eq⟩ := covers (2*M)
  by_cases h : M < b
  · exact ⟨b,h,2*M+1,hb⟩
  · exact ⟨c,by omega,2*M+1,hc⟩

end DenseSidon.Greedy

#print axioms DenseSidon.Greedy.union_sidon
#print axioms DenseSidon.Greedy.covers
#print axioms DenseSidon.Greedy.union_unbounded
