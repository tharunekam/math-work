import PairGlobal

/-! Restrict a 92-cell upper bound to ordered pairs of extremal 46-cell cardinalities. -/

namespace Green17Upper.Segments

def rev92 (f : Nat → Bool) (i : Nat) := f (91-i)

theorem reverse92_free {f : Nat → Bool} (free : NoAP f 92) : NoAP (rev92 f) 92 := by
  intro a d dp lim ra rb rc
  apply free (91-(a+2*d)) d dp (by omega) rc
  · rwa [show 91-(a+2*d)+d=91-(a+d) by omega]
  · rwa [show 91-(a+2*d)+2*d=91-a by omega]

theorem reverse92_tally (f : Nat → Bool) (i n : Nat) (inside : i+n ≤ 92) :
    tally (rev92 f) i n = tally f (92-(i+n)) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change (if f (91-i) then 1 else 0) + tally (rev92 f) (i+1) n = tally f (92-(i+(n+1))) (n+1)
    have step := join_tally f (92-(i+(n+1))) n 1
    rw [ih _ (by omega),step]
    rw [show 92-(i+1+n)=92-(i+(n+1)) by omega,
        show 92-(i+(n+1))+n=91-i by omega]
    simp [tally,Nat.add_comm]


abbrev Short46 := ∀ f : Nat → Bool, NoAP f 46 → tally f 0 46 ≤ 16
abbrev WindowBound (n cap : Nat) := ∀ f : Nat → Bool, NoAP f n → tally f 0 n ≤ cap
abbrev Excludes (a b : Nat) := ∀ f : Nat → Bool, NoAP f 92 →
  a ≤ tally f 0 46 → b ≤ tally f 46 46 → False

theorem cap_from_cuts (cap : Nat) (short : Short46)
    (cuts : ∀ l, l≤16 → cap+1≤2*l → Excludes l (cap+1-l)) : WindowBound 92 cap := by
  intro f free
  have ordered (g : Nat → Bool) (hf : NoAP g 92) (order : tally g 46 46 ≤ tally g 0 46) :
      tally g 0 92 ≤ cap := by
    have limit : tally g 0 46 ≤ 16 := short g (by
      intro a d pos bound first middle last
      exact hf a d pos (by omega) first middle last)
    have both : tally g 0 92=tally g 0 46+tally g 46 46 := join_tally g 0 46 46
    apply Classical.byContradiction
    intro exceeded
    let l := min (tally g 0 46) (cap+1)
    have within : l≤16 := by dsimp [l];omega
    have high : cap+1≤2*l := by dsimp [l];omega
    exact cuts l within high g hf (by dsimp [l];omega) (by dsimp [l];omega)
  by_cases order : tally f 46 46 ≤ tally f 0 46
  · exact ordered f free order
  · have first : tally (rev92 f) 0 46=tally f 46 46 := reverse92_tally f 0 46 (by decide)
    have second : tally (rev92 f) 46 46=tally f 0 46 := reverse92_tally f 46 46 (by decide)
    have whole : tally (rev92 f) 0 92=tally f 0 92 := reverse92_tally f 0 92 (by decide)
    rw [←whole]
    exact ordered _ (reverse92_free free) (by omega)

theorem thirty (short : Short46) (cut : Excludes 16 15) : WindowBound 92 30 := by
  apply cap_from_cuts 30 short
  intro l hl hh
  have eq : l=16 := by omega
  subst l
  exact cut

theorem twenty_nine (short : Short46) (cut16 : Excludes 16 14) (cut15 : Excludes 15 15) : WindowBound 92 29 := by
  apply cap_from_cuts 29 short
  intro l hl hh
  have cases : l=16 ∨ l=15 := by omega
  rcases cases with rfl | rfl
  · exact cut16
  · exact cut15

theorem twenty_eight (short : Short46) (cut16 : Excludes 16 13) (cut15 : Excludes 15 14) : WindowBound 92 28 := by
  apply cap_from_cuts 28 short
  intro l hl hh
  have cases : l=16 ∨ l=15 := by omega
  rcases cases with rfl | rfl
  · exact cut16
  · exact cut15

theorem blue_tail_upper (cap : Nat) (bound92 : WindowBound 92 cap)
    (r : Fin 278 → Bool) (hr : RedFree r)
    (last : r (Fin.ofNat 278 277) = false) (penult : r (Fin.ofNat 278 276) = false) :
    tally (color r) 0 278 ≤ 3*cap := by
  have center : NoAP (color r) 278 := by
    intro a d dp lim ra rb rc
    apply hr ⟨a,by omega⟩ ⟨d,by omega⟩ dp (by dsimp;omega)
    intro t
    change color r (a+t.val*d) = true
    have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases ht with h | h | h
    · simpa [h] using ra
    · simpa [h] using rb
    · simpa [h] using rc
  have band (s : Nat) (fits : s+92 ≤ 278) : tally (color r) s 92 ≤ cap := by
    have q := bound92 _ (Pair.shift center s 92 fits)
    rwa [shift_tally,Nat.add_zero] at q
  have a := band 0 (by decide)
  have b := band 92 (by decide)
  have c := band 184 (by decide)
  have ab : tally (color r) 0 184=tally (color r) 0 92+tally (color r) 92 92 := join_tally _ 0 92 92
  have abc : tally (color r) 0 276=tally (color r) 0 184+tally (color r) 184 92 := join_tally _ 0 184 92
  have sum : tally (color r) 0 278=tally (color r) 0 276+tally (color r) 276 2 := join_tally _ 0 276 2
  have empty : tally (color r) 276 2 = 0 := by
    change (if r (Fin.ofNat 278 276) then 1 else 0) +
      ((if r (Fin.ofNat 278 277) then 1 else 0) + 0) = 0
    rw [last,penult]
    decide
  omega

#print axioms cap_from_cuts
#print axioms thirty
#print axioms twenty_nine
#print axioms twenty_eight
#print axioms blue_tail_upper
end Green17Upper.Segments
