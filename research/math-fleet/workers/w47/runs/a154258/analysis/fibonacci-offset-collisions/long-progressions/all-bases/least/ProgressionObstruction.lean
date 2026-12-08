import SeparatedProgressions

set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.LeastUniversalSteps
open A154258.SeparatedProgressions A154258.ShiftDifference

def limit (d : ℕ) : ℕ := if d<98 then 2 else if d<653 then 12 else if d<6919 then 290 else 1024

structure Row where
  multiple : ℕ
  first : ℕ
  second : ℕ
  nextFirst : ℕ
  nextSecond : ℕ
deriving Inhabited

private def usable (s t : ℕ) : Prop := 2≤s ∧ 2≤t ∧ (Nat.fastFib s%2=1 ∨ Nat.fastFib t%2=1)
private instance (s t : ℕ) : Decidable (usable s t) := by unfold usable; infer_instance
private def val (s t : ℕ) : ℕ := Nat.fastFib s+(Nat.fastFib t)^2

def Valid (d : ℕ) (r : Row) : Prop :=
  0<r.multiple ∧ r.multiple<limit d ∧ usable r.first r.second ∧ usable r.nextFirst r.nextSecond ∧
    val r.first r.second+r.multiple*d=val r.nextFirst r.nextSecond
instance (d : ℕ) (r : Row) : Decidable (Valid d r) := by unfold Valid; infer_instance

private theorem off {s t : ℕ} (ok : usable s t) : Off (val s t) := by
  obtain ⟨si,ti,par⟩ := ok
  simp only [Nat.fastFib_eq] at par
  exact ⟨s,t,⟨si,ti,par.imp Nat.odd_iff.mpr Nat.odd_iff.mpr⟩,by simp only [shift,val,Nat.fastFib_eq]⟩

def Fails (d L : ℕ) : Prop := ∃ t n, 0<t ∧ t<L ∧ Witness n 3 ∧ Witness (n+t*d) 3

theorem common_three {d : ℕ} {r : Row} (cert : Valid d r) : Fails d (limit d) := by
  obtain ⟨positive,lt,aa,bb,eq⟩ := cert
  let u:=val r.first r.second
  let v:=val r.nextFirst r.nextSecond
  have step : u+r.multiple*d=v := eq
  have prime : Nat.Prime 3 := by decide
  have odd : Odd (3:ℕ) := by decide
  exact ⟨r.multiple,3+u,positive,lt,⟨prime,odd,u,off aa,rfl⟩,
    ⟨prime,odd,v,off bb,by omega⟩⟩

#print axioms common_three
end A154258.LeastUniversalSteps
