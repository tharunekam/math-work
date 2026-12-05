prelude
import Init.Tactics
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Basic
import Init.Data.AC

namespace OMA.A093811Blocks

def addRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => addRange f n + f n

theorem addRange_congr {f g : Nat → Nat} (n : Nat) (same : ∀ i, i < n → f i = g i) :
    addRange f n = addRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [addRange, addRange, ih (fun i hi => same i (by omega)), same n (by omega)]

theorem addRange_add (f : Nat → Nat) (a b : Nat) :
    addRange f (a+b) = addRange f a + addRange (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [addRange]
  | succ b ih => rw [Nat.add_succ, addRange, ih, addRange, Nat.add_assoc]

theorem addRange_scale (f : Nat → Nat) (c n : Nat) :
    addRange (fun i => c*f i) n = c*addRange f n := by
  induction n with
  | zero => simp [addRange]
  | succ n ih => rw [addRange, addRange, ih, Nat.mul_add]

theorem addRange_blocks (f : Nat → Nat) (a b : Nat) :
    addRange f (a*b) = addRange (fun i => addRange (fun j => f (i*b+j)) b) a := by
  induction a with
  | zero => simp [addRange]
  | succ a ih => rw [Nat.succ_mul, addRange_add, addRange, ih]

theorem suffix_mass (w : Nat → Nat) (block : ∀ h, 0<h →
    addRange (fun r => w (10*h+r)) 10 = 45*w h) (h a : Nat) (positive : 0<h) :
    addRange (fun j => w (10^a*h+j)) (10^a) = 45^a*w h := by
  induction a with
  | zero => simp [addRange]
  | succ a ih =>
    simp only [Nat.pow_succ]
    rw [addRange_blocks]
    calc
      _ = addRange (fun i => 45*w (10^a*h+i)) (10^a) := by
        apply addRange_congr
        intro i _
        calc
          _ = addRange (fun j => w (10*(10^a*h+i)+j)) 10 := by
            apply addRange_congr
            intro j _
            change w (10^a*10*h+(i*10+j))=_
            rw [Nat.mul_add]
            ac_rfl
          _ = _ := block _ (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide : 0<10)) positive) (Nat.le_add_right _ _))
      _ = _ := by rw [addRange_scale, ih]; ac_rfl

theorem interval_mass (w : Nat → Nat) (block : ∀ h, 0<h →
    addRange (fun r => w (10*h+r)) 10 = 45*w h) (low length places : Nat) (positive : 0<low) :
    addRange (fun j => w (low*10^places+j)) (length*10^places) =
      45^places * addRange (fun i => w (low+i)) length := by
  rw [addRange_blocks, ← addRange_scale]
  apply addRange_congr
  intro i _
  calc
    _ = addRange (fun j => w (10^places*(low+i)+j)) (10^places) := by
      apply addRange_congr
      intro j _
      change w (low*10^places+(i*10^places+j))=_
      rw [Nat.mul_add]
      ac_rfl
    _ = _ := suffix_mass w block (low+i) places (by omega)
end OMA.A093811Blocks
