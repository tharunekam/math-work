module

prelude
public import CoreBoundedSelectedFactors
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
namespace A154258.ResidueCertificate.Core.FourteenLower

private theorem fib_step (n : Nat) : fib n ≤ fib (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    change (fibPair n).2 ≤ (fibPair n).1+(fibPair n).2
    omega
private theorem fib_mono {a b : Nat} (h : a ≤ b) : fib a ≤ fib b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fib_step _)

theorem bounded_indices {h : Nat} (small : h ≤ 142132) (e : Eligible h) :
    ∃ (s : Fin 27) (t : Fin 15), 2 ≤ s.val ∧ 2 ≤ t.val ∧
      (fib s.val%2=1 ∨ fib t.val%2=1) ∧ fib s.val+fib t.val^2=h := by
  obtain ⟨s,t,hs,ht,par,eq⟩ := e
  have sb : s < 27 := by
    apply Classical.byContradiction
    intro bad
    have l := fib_mono (show 27≤s by omega)
    change 196418 ≤ fib s at l
    omega
  have tb : t < 15 := by
    apply Classical.byContradiction
    intro bad
    have l := fib_mono (show 15≤t by omega)
    change 610 ≤ fib t at l
    have sq := Nat.mul_le_mul l l
    change 372100 ≤ fib t*fib t at sq
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at eq
    omega
  exact ⟨⟨s,sb⟩,⟨t,tb⟩,hs,ht,par,eq⟩

private def at1157 (i : Fin 14) : Nat :=
  #[1153,1151,1129,1093,983,967,661,13,31,5,3,7,11,19][i.val]!
private theorem big1157 : ∀ i, 1 < at1157 i := by decide +kernel
private theorem covers1157 : ∀ s : Fin 27, ∀ t : Fin 15,
    2 ≤ s.val → 2 ≤ t.val → (fib s.val%2=1 ∨ fib t.val%2=1) →
    let h := fib s.val + fib t.val^2
    3 ≤ 1157-h → (1157-h)%2=1 → ∃ i, at1157 i ∣ 1157-h := by decide +kernel

/-- Even unrestricted shifts cannot repair the last bad input. -/
theorem failure_at_1157 : ¬Avoids 14 1157 := by
  intro a
  obtain ⟨h,e,sz,odd,free⟩ := a at1157 big1157
  obtain ⟨s,t,hs,ht,par,eq⟩ := bounded_indices (by omega) e
  subst h
  obtain ⟨i,hit⟩ := covers1157 s t hs ht par sz odd
  exact free i hit

def rep : Nat := 334442025377720753661
def period : Nat := 484774320230038208370
private def palette (i : Fin 14) : Nat := #[3,5,7,11,17,13,19,23,29,61,89,59,449,521][i.val]!
private theorem palette_spec : ∀ i, 1 < palette i ∧ palette i ∣ period := by decide +kernel
private theorem finite_cover : ∀ s : Fin 27, ∀ t : Fin 15,
    2 ≤ s.val → 2 ≤ t.val → (fib s.val%2=1 ∨ fib t.val%2=1) →
    let h := fib s.val + fib t.val^2
    h ≤ 142131 → h%2=0 → ∃ i, palette i ∣ rep-h := by decide +kernel

/-- An unbounded arithmetic progression defeats every smaller uniform shift bound. -/
theorem fails_below_142132 (k : Nat) :
    ¬AvoidsWithin 14 (rep + period*k) 142131 := by
  intro a
  obtain ⟨h,⟨e,b,sz,odd⟩,free⟩ := a palette (fun i => (palette_spec i).1)
  obtain ⟨s,t,hs,ht,par,eq⟩ := bounded_indices (by omega) e
  have parity : h%2=0 := by unfold rep period at odd sz; omega
  have inRange : h ≤ rep := by unfold rep; omega
  obtain ⟨i,base⟩ := finite_cover s t hs ht par (eq.symm ▸ b) (eq.symm ▸ parity)
  rw [eq] at base
  have extra := Nat.dvd_trans (palette_spec i).2 (Nat.dvd_mul_right period k)
  apply free i
  rw [show rep+period*k-h = (rep-h)+period*k by omega]
  exact Nat.dvd_add base extra

#print axioms failure_at_1157
#print axioms fails_below_142132
end A154258.ResidueCertificate.Core.FourteenLower
