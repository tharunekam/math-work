import Combined44
import WindowBound90

namespace Erdos142Interval90.CertifiedContiguous
open FourTermInterval

def backwards (s : Nat → Bool) (i : Nat) : Bool := s (89-i)

theorem backwards_free {s : Nat → Bool} (free : Free s 90) : Free (backwards s) 90 := by
  intro a d positive within p0 p1 p2 p3
  have e0 : 89-(a+3*d)+3*d=89-a := by omega
  have e1 : 89-(a+3*d)+2*d=89-(a+d) := by omega
  have e2 : 89-(a+3*d)+d=89-(a+2*d) := by omega
  exact free (89-(a+3*d)) d positive (by omega) p3
    (by simpa only [backwards,e2] using p2)
    (by simpa only [backwards,e1] using p1)
    (by simpa only [backwards,e0] using p0)

theorem backwards_count (s : Nat → Bool) (i n : Nat) (within : i+n≤90) :
    count (backwards s) i n = count s (90-i-n) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have rest := ih (i+1) (by omega)
    have base : 90-(i+1)-n = 90-i-(n+1) := by omega
    have last : 90-i-(n+1)+n = 89-i := by omega
    have append : count s (90-i-(n+1)) (n+1) =
        count s (90-i-(n+1)) n + (if s (89-i) then 1 else 0) := by
      rw [count_append,last]
      simp only [count,Nat.add_zero]
    rw [count,rest,base,append]
    exact Nat.add_comm _ _

def DenseCase (k : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → count s 0 45 = k → count s 0 90 ≤ 40

theorem upper40_of_two (twentyOne : DenseCase 21) (twentyTwo : DenseCase 22) :
    ∀ s : Nat → Bool, Free s 90 → count s 0 90 ≤ 40 := by
  intro s free
  apply Nat.le_of_not_lt
  intro high
  have both := (exact_density free).1 (by omega)
  have sum : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  have eliminate (v : Nat → Bool) (fv : Free v 90) (large : 40<count v 0 90)
      (lower : 21≤count v 0 45) (upper : count v 0 45≤22) : False := by
    have pair : count v 0 45=21 ∨ count v 0 45=22 := by omega
    rcases pair with one | two
    · have bound := twentyOne v fv one
      omega
    · have bound := twentyTwo v fv two
      omega
  by_cases left : 21≤count s 0 45
  · exact eliminate s free high left both.1
  · have right : 21≤count s 45 45 := by omega
    have same : count (backwards s) 0 90 = count s 0 90 := backwards_count s 0 90 (by decide)
    have exchanged : count (backwards s) 0 45 = count s 45 45 := backwards_count s 0 45 (by decide)
    exact eliminate (backwards s) (backwards_free free) (by omega) (by omega) (by omega)

theorem upper40_iff_two :
    (∀ s : Nat → Bool, Free s 90 → count s 0 90 ≤ 40) ↔
    DenseCase 21 ∧ DenseCase 22 := by
  constructor
  · intro bound
    exact ⟨fun s h _=>bound s h,fun s h _=>bound s h⟩
  · rintro ⟨h21,h22⟩
    exact upper40_of_two h21 h22

end Erdos142Interval90.CertifiedContiguous
