import SeparatedProgressions
import TrialPrime
import Mathlib.Data.List.Nodup

set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.GenuineProgression
open A154258.SeparatedProgressions A154258.ShiftDifference

abbrev Edge := ℕ × ℕ × ℕ
def value (s t : ℕ) : ℕ := Nat.fastFib s+(Nat.fastFib t)^2

def Good (n p s t : ℕ) : Prop :=
  PrimeTest p ∧ p%2=1 ∧ 1<s ∧ 1<t ∧
    (Nat.fastFib s%2=1 ∨ Nat.fastFib t%2=1) ∧ p+value s t=n
instance (n p s t : ℕ) : Decidable (Good n p s t) := by unfold Good; infer_instance

theorem genuine {n p s t : ℕ} (hi : n≤11545774) (g : Good n p s t) : Witness n p := by
  obtain ⟨pr,odd,si,ti,par,eq⟩ := g
  have top : p≤11545774 := by omega
  have elig : Eligible s t := ⟨by omega,by omega,by
    simp only [Nat.fastFib_eq] at par
    exact par.imp Nat.odd_iff.mpr Nat.odd_iff.mpr⟩
  exact ⟨(prime_test top).mp pr,Nat.odd_iff.mpr odd,shift s t,⟨s,t,elig,rfl⟩,by
    simpa only [value,shift,Nat.fastFib_eq] using eq⟩

def full (n : ℕ) (w : List Edge) : Prop :=
  (w.map Prod.fst).Nodup ∧ (∀ e∈w, Good n e.1 e.2.1 e.2.2) ∧
    (∀ i : Fin 36, ∀ j : Fin 19, let p:=n-value i.val j.val
        Good n p i.val j.val → p ∈ w.map Prod.fst)

instance (n : ℕ) (w : List Edge) : Decidable (full n w) := by unfold full; infer_instance

def matching (n : ℕ) (w : List Edge) : Prop :=
  w.length=6 ∧ (w.map Prod.fst).Nodup ∧ (w.map (fun e => e.2.1)).Nodup ∧
  (w.map (fun e => e.2.2)).Nodup ∧ ∀ e∈w, Good n e.1 e.2.1 e.2.2
instance (n : ℕ) (w : List Edge) : Decidable (matching n w) := by unfold matching; infer_instance

theorem edge_bounds {n p s t : ℕ} (hi : n≤11545774) (eq : p+shift s t=n) : s<36 ∧ t<19 := by
  unfold shift at eq
  constructor
  · by_contra! big
    have bound : 14930352≤Nat.fib s := Nat.fib_mono big
    omega
  · by_contra! big
    have bound : 17480761≤(Nat.fib t)^2 := Nat.pow_le_pow_left (Nat.fib_mono big) 2
    omega

theorem exact_menu {n p : ℕ} {w : List Edge} (hi : n≤11545774) (valid : full n w) :
    Witness n p ↔ p∈w.map Prod.fst := by
  constructor
  · rintro ⟨prime,odd,u,⟨s,t,ok,eq⟩,sum⟩
    obtain ⟨si,ti,par⟩ := ok
    have arithmetic : p+shift s t=n := by omega
    have bounds := edge_bounds hi arithmetic
    have ep : p+value s t=n := by simpa only [value,shift,Nat.fastFib_eq] using arithmetic
    have g : Good n p s t := ⟨(prime_test (by omega)).mpr prime,Nat.odd_iff.mp odd,
      by omega,by omega,by simpa only [Nat.fastFib_eq] using par.imp Nat.odd_iff.mp Nat.odd_iff.mp,ep⟩
    have sub : n-value s t=p := by omega
    have row := valid.2.2 ⟨s,bounds.1⟩ ⟨t,bounds.2⟩
    change Good n (n-value s t) s t → n-value s t∈w.map Prod.fst at row
    rw [sub] at row
    exact row g
  · intro mem
    obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
    exact eq ▸ genuine hi (valid.2.1 e he)

#print axioms genuine
#print axioms edge_bounds
#print axioms exact_menu
end A154258.GenuineProgression
