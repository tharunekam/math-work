import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace A154258.RigidProgression

private theorem period_pair (j : Nat) :
    Nat.fib (j+120) ≡ Nat.fib j [MOD 83886] ∧
    Nat.fib (j+120+1) ≡ Nat.fib (j+1) [MOD 83886] := by
  induction j with
  | zero =>
    constructor <;> change Nat.fib _ % 83886 = Nat.fib _ % 83886 <;>
      simp only [← Nat.fastFib_eq] <;> decide +kernel
  | succ j ih =>
    constructor
    · simpa only [show j+1+120=j+120+1 by omega] using ih.2
    · rw [show j+1+120+1=j+120+2 by omega, show j+1+1=j+2 by omega,
        Nat.fib_add_two (n := j+120), Nat.fib_add_two (n := j)]
      exact ih.1.add ih.2

private theorem periodic_reduction (j : Nat) :
    Nat.fib j ≡ Nat.fib (j%120) [MOD 83886] := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases low : j < 120
    · rw [Nat.mod_eq_of_lt low]
    · let k := j-120
      have e : k+120=j := by dsimp [k]; omega
      have r : k%120=j%120 := by omega
      have x := (period_pair k).1
      rw [e] at x
      have y := ih k (by omega)
      rw [r] at y
      exact x.trans y

private def squareResidue (r : Nat) := (Nat.fastFib r)^2 % 83886
private def residue (r : Nat) := (47386+83886-squareResidue r)%83886
private def factor (r : Nat) :=
  let e := residue r
  if e%2=0 then 2 else if e%3=0 then 3 else if e%11=0 then 11
  else if e%31=0 then 31 else 41

private def condition (r : Nat) : Prop :=
  1 < factor r ∧ factor r < 83886 ∧ factor r ∣ 83886 ∧ factor r ∣ residue r ∧
  (residue r = factor r → residue r = 31 ∧ (r%60=20 ∨ r%60=40)) ∧
  ((r%60=20 ∨ r%60=40) → (31+squareResidue r)%83886=47386)

private instance (r : Nat) : Decidable (condition r) := by
  unfold condition
  infer_instance

private theorem table (r : Nat) (hr : r<120) : condition r := by
  have scan : (List.range 120).all (fun i => decide (condition i)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp scan r (List.mem_range.mpr hr))

/-- On this progression a prime at a Fibonacci-square deficit must equal 31,
and the allowed squared indices are exact. -/
theorem only_31 (p t : Nat) (hp : p.Prime) :
    (p + Nat.fib t^2)%83886 = 47386 ↔ p=31 ∧ (t%60=20 ∨ t%60=40) := by
  let r := t%120
  have small : r<120 := Nat.mod_lt _ (by decide)
  have reduced : Nat.fib t^2 ≡ Nat.fib r^2 [MOD 83886] :=
    Nat.ModEq.pow 2 (periodic_reduction t)
  have replaceP : (p+Nat.fib t^2)%83886 = (p%83886+squareResidue r)%83886 := by
    calc
      _ = (p+Nat.fib r^2)%83886 := Nat.ModEq.add (Nat.ModEq.refl p) reduced
      _ = _ := by simpa only [squareResidue,Nat.fastFib_eq] using Nat.add_mod p (Nat.fib r^2) 83886
  have si : squareResidue r < 83886 := Nat.mod_lt _ (by decide)
  have pr : p%83886 < 83886 := Nat.mod_lt _ (by decide)
  have cycle : r%60=t%60 := Nat.mod_mod_of_dvd _ (by decide : 60 ∣ 120)
  obtain ⟨large,upper,dm,dr,one,back⟩ := table r small
  constructor
  · intro H
    rw [replaceP] at H
    have rem : p%83886=residue r := by unfold residue; omega
    have dp : factor r ∣ p := by
      obtain ⟨a,ha⟩ := dr
      obtain ⟨b,hb⟩ := dm
      refine ⟨a+b*(p/83886),?_⟩
      calc
        p = p%83886 + 83886*(p/83886) := (Nat.mod_add_div p 83886).symm
        _ = residue r + 83886*(p/83886) := by rw [rem]
        _ = factor r*a + (factor r*b)*(p/83886) := by
          rw [ha]
          exact congrArg (fun x : Nat => factor r*a + x*(p/83886)) hb
        _ = factor r*(a+b*(p/83886)) := by rw [Nat.mul_add,Nat.mul_assoc]
    have eq : factor r=p := (Nat.dvd_prime hp).mp dp |>.resolve_left (by omega)
    have same : residue r=factor r := by
      have pm : p%83886=p := Nat.mod_eq_of_lt (by omega)
      omega
    obtain ⟨v,w⟩ := one same
    exact ⟨by omega,by simpa only [cycle] using w⟩
  · rintro ⟨rfl,w⟩
    rw [replaceP]
    exact back (by simpa only [cycle] using w)

end A154258.RigidProgression

#print axioms A154258.RigidProgression.only_31
