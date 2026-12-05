import ResidualData

namespace EricksonInterior.Residual
open OMA.EricksonBoundary

def boxLo (w : MarkedCase) (i j : Nat) :=
  i*j + sideLo w.qa w.a w.r i + sideLo w.qb w.b w.s j + 1

def boxHi (w : MarkedCase) (i j : Nat) :=
  i*j + sideHi w.qa w.r i + sideHi w.qb w.s j + 1

private theorem monoLo (q : Bool) (n r j j' : Nat) (h : j≤j') :
    sideLo q n r j ≤ sideLo q n r j' := by
  cases q with
  | false => simp [sideLo] <;> omega
  | true =>
    change (if j=0 then 0 else 1) ≤ (if j'=0 then 0 else 1)
    split <;> split <;> omega

private theorem monoHi (q : Bool) (r j j' : Nat) (h : j≤j') :
    sideHi q r j ≤ sideHi q r j' := by
  cases q with
  | false => simp [sideHi] <;> omega
  | true =>
    change (if j=0 then 0 else 1) ≤ (if j'=0 then 0 else 1)
    split <;> split <;> omega

private theorem boxLo_mono (w : MarkedCase) (i j j' : Nat) (h : j≤j') :
    boxLo w i j ≤ boxLo w i j' := by
  have hm := Nat.mul_le_mul_left i h
  have hs := monoLo w.qb w.b w.s j j' h
  unfold boxLo
  omega

private theorem boxHi_mono (w : MarkedCase) (i j j' : Nat) (h : j≤j') :
    boxHi w i j ≤ boxHi w i j' := by
  have hm := Nat.mul_le_mul_left i h
  have hs := monoHi w.qb w.s j j' h
  unfold boxHi
  omega

/-- Guess the first right class size whose maximum attainable palette reaches m.
The two explicit boundary checks below are sufficient even if the guess is inexact. -/
def boxSplit (w : MarkedCase) (i : Nat) :=
  let k := w.m - (sideHi w.qa w.r i+1)
  let t := if k ≤ (i+1)*w.s then (k+i)/(i+1)
    else if i=0 then w.b+1 else (k-w.s+i-1)/i
  min (w.b+1) t

def rowOK (w : MarkedCase) (i : Nat) : Bool :=
  let t := boxSplit w i
  decide ((t=0 ∨ boxHi w i (t-1)<w.m) ∧ (w.b<t ∨ w.m<boxLo w i t))

def fastMarked (w : MarkedCase) : Bool :=
  decide (0 < w.a ∧ 0 < w.b ∧ w.r ≤ w.a ∧ w.s ≤ w.b ∧ w.c = w.a*w.b+(w.r+w.s)+1) &&
  (!w.qa || decide (w.r=1)) && (!w.qb || decide (w.s=1)) &&
  (List.range (w.a+1)).all (rowOK w)

private theorem rowOK_sound (w : MarkedCase) (i : Nat) (good : rowOK w i = true)
    (j : Nat) (h : j≤w.b) : w.m<boxLo w i j ∨ boxHi w i j<w.m := by
  let t := boxSplit w i
  change decide ((t=0 ∨ boxHi w i (t-1)<w.m) ∧ (w.b<t ∨ w.m<boxLo w i t))=true at good
  obtain ⟨upper,lower⟩ := of_decide_eq_true good
  by_cases hj : j<t
  · have le := boxHi_mono w i j (t-1) (by omega)
    exact Or.inr (by omega)
  · have le := boxLo_mono w i t j (by omega)
    exact Or.inl (by omega)

theorem fastMarked_sound {w : MarkedCase} (ok : fastMarked w=true) : markedEntry w=true := by
  unfold fastMarked at ok
  unfold markedEntry
  simp only [Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1, List.all_eq_true.mpr ?_⟩
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  exact rowOK_sound w i (List.all_eq_true.mp ok.2 i hi) j (by have := List.mem_range.mp hj; omega)

def quick : Entry → Bool
  | .marked w => fastMarked w
  | e@(.hom _) => good e

theorem quick_sound {e : Entry} (h : quick e=true) : good e=true := by
  cases e with
  | marked w => exact fastMarked_sound h
  | hom w => exact h

end EricksonInterior.Residual
