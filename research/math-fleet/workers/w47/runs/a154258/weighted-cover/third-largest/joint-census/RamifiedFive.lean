prelude
import Init
import Init.Omega

namespace A154258.RamifiedFive

def step : Nat × Nat → Nat × Nat
  | (a,b) => (b,(a+b)%5)

def state : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => step (state n)

theorem shift20 (n : Nat) : state (n+20) = state n := by
  induction n with
  | zero => decide
  | succ n ih => exact congrArg step ih

theorem multiples20 (n t : Nat) : state (n+20*t) = state n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, shift20, ih]

theorem state_mod (n : Nat) : state n = state (n%20) := by
  calc
    state n = state (n%20 + 20*(n/20)) := congrArg state (Nat.mod_add_div n 20).symm
    _ = state (n%20) := multiples20 _ _

private def directCodes : Array Nat := #[50, 87, 96, 41, 32, 94, 30, 76, 21, 85, 83, 10, 92, 74, 65, 72, 63, 90, 54, 81, 61, 43, 52, 70, 98, 50, 96, 32, 87, 41, 94, 76, 85, 30, 21, 83, 92, 65, 10, 74, 72, 90, 81, 63, 54, 61, 52, 98, 43, 70, 50, 32, 41, 96, 87, 94, 85, 21, 76, 30, 83, 65, 74, 92, 10, 72, 81, 54, 90, 63, 61, 98, 70, 52, 43, 50, 41, 87, 32, 96, 94, 21, 30, 85, 76, 83, 74, 10, 65, 92, 72, 54, 63, 81, 90, 61, 70, 43, 98, 52]

private def squareCodes : Array Nat := #[0, 17, 100, 100, 21, 24, 15, 100, 100, 11, 18, 5, 100, 100, 22, 12, 16, 100, 100, 20, 6, 23, 100, 100, 10, 0, 21, 100, 100, 17, 24, 11, 100, 100, 15, 18, 22, 100, 100, 5, 12, 20, 100, 100, 16, 6, 10, 100, 100, 23, 0, 17, 100, 100, 21, 24, 15, 100, 100, 11, 18, 5, 100, 100, 22, 12, 16, 100, 100, 20, 6, 23, 100, 100, 10, 0, 21, 100, 100, 17, 24, 11, 100, 100, 15, 18, 22, 100, 100, 5, 12, 20, 100, 100, 16, 6, 10, 100, 100, 23]

def directCode (a r : Nat) : Nat := directCodes[a*5+r]?.getD 100
def squareCode (a r : Nat) : Nat := squareCodes[a*5+r]?.getD 100


private def directRow (a : Nat) : Prop := ∀ (r : Fin 5) (i : Fin 10),
  (state ((a+6*i.val)%20)).1=r.val ↔ i.val=directCode a r.val%10 ∨ i.val=(directCode a r.val/10)%10

private theorem directRows : (a : Nat) → a < 20 → directRow a
  | 0, _ => by unfold directRow; decide
  | 1, _ => by unfold directRow; decide
  | 2, _ => by unfold directRow; decide
  | 3, _ => by unfold directRow; decide
  | 4, _ => by unfold directRow; decide
  | 5, _ => by unfold directRow; decide
  | 6, _ => by unfold directRow; decide
  | 7, _ => by unfold directRow; decide
  | 8, _ => by unfold directRow; decide
  | 9, _ => by unfold directRow; decide
  | 10, _ => by unfold directRow; decide
  | 11, _ => by unfold directRow; decide
  | 12, _ => by unfold directRow; decide
  | 13, _ => by unfold directRow; decide
  | 14, _ => by unfold directRow; decide
  | 15, _ => by unfold directRow; decide
  | 16, _ => by unfold directRow; decide
  | 17, _ => by unfold directRow; decide
  | 18, _ => by unfold directRow; decide
  | 19, _ => by unfold directRow; decide
  | n+20, h => by omega

theorem direct_table (a : Fin 20) (r : Fin 5) (i : Fin 10) :
    (state ((a.val+6*i.val)%20)).1=r.val ↔ i.val=directCode a.val r.val%10 ∨ i.val=(directCode a.val r.val/10)%10 := directRows a.val a.isLt r i

private def squaredRow (a : Nat) : Prop := ∀ (r : Fin 5) (i : Fin 10),
  ((state ((a+6*i.val)%20)).1)^2%5=r.val ↔ squareCode a r.val<100 ∧ (i.val%5=squareCode a r.val%5 ∨ i.val%5=(squareCode a r.val/5)%5)

private theorem squaredRows : (a : Nat) → a < 20 → squaredRow a
  | 0, _ => by unfold squaredRow; decide
  | 1, _ => by unfold squaredRow; decide
  | 2, _ => by unfold squaredRow; decide
  | 3, _ => by unfold squaredRow; decide
  | 4, _ => by unfold squaredRow; decide
  | 5, _ => by unfold squaredRow; decide
  | 6, _ => by unfold squaredRow; decide
  | 7, _ => by unfold squaredRow; decide
  | 8, _ => by unfold squaredRow; decide
  | 9, _ => by unfold squaredRow; decide
  | 10, _ => by unfold squaredRow; decide
  | 11, _ => by unfold squaredRow; decide
  | 12, _ => by unfold squaredRow; decide
  | 13, _ => by unfold squaredRow; decide
  | 14, _ => by unfold squaredRow; decide
  | 15, _ => by unfold squaredRow; decide
  | 16, _ => by unfold squaredRow; decide
  | 17, _ => by unfold squaredRow; decide
  | 18, _ => by unfold squaredRow; decide
  | 19, _ => by unfold squaredRow; decide
  | n+20, h => by omega

theorem squared_table (a : Fin 20) (r : Fin 5) (i : Fin 10) :
    ((state ((a.val+6*i.val)%20)).1)^2%5=r.val ↔ squareCode a.val r.val<100 ∧ (i.val%5=squareCode a.val r.val%5 ∨ i.val%5=(squareCode a.val r.val/5)%5) := squaredRows a.val a.isLt r i

#print axioms direct_table
#print axioms squared_table

end A154258.RamifiedFive
