import SeparatedProgressions
import Mathlib.Tactic.Ring

set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace A154258.SeparatedProgressions

def Table (step cap B : ℕ) : Prop :=
  ∀ i j : Fin B, let x:=Nat.fastFib i.val; let y:=Nat.fastFib j.val
    (x<y → x%step=y%step → cap≤y-x) ∧
    (2≤i.val → 2≤j.val → x^2<y^2 → x^2%step=y^2%step → cap≤y^2-x^2)

instance (step cap B : ℕ) : Decidable (Table step cap B) := by unfold Table; infer_instance

private theorem large_endpoint {cap B i j : ℕ} (cut : cap≤Nat.fib (B-2)) (start : 4≤B)
    (xy : Nat.fib i<Nat.fib j) (small : Nat.fib j-Nat.fib i<cap) : i<B ∧ j<B := by
  have ij : i<j := by
    by_contra! bad
    exact (Nat.not_lt_of_ge (Nat.fib_mono bad)) xy
  have bound : j<B := by
    by_contra! big
    have lower : cap≤Nat.fib (j-2) := cut.trans (Nat.fib_mono (by omega))
    have prev := Nat.fib_mono (show i≤j-2+1 by omega)
    have eq : Nat.fib j=Nat.fib (j-2)+Nat.fib (j-2+1) := by
      simpa only [show j-2+2=j by omega] using (Nat.fib_add_two (n:=j-2))
    omega
  exact ⟨by omega,bound⟩

private theorem square_gap {x y : ℕ} (xy : x≤y) : y-x≤y^2-x^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le xy
  cases t with
  | zero => simp
  | succ t =>
    have prod : (x+(t+1))^2=x^2+(t+1)+(2*x*(t+1)+t*(t+1)) := by ring
    omega

theorem short_multiple_free {step cap B t : ℕ} (tab : Table step cap B)
    (cut : cap≤Nat.fib (B-2)) (start : 4≤B) (pos : 0<t*step) (lim : t*step<cap) :
    AxisFree (t*step) := by
  constructor
  · intro i j eq
    have xy : Nat.fib i<Nat.fib j := by omega
    obtain ⟨hi,hj⟩ := large_endpoint cut start xy (by omega)
    have row := (tab ⟨i,hi⟩ ⟨j,hj⟩).1
    simp only [Nat.fastFib_eq] at row
    have same : Nat.fib i%step=Nat.fib j%step := by rw [←eq]; simp [Nat.add_mod]
    have violation := row xy same
    omega
  · intro i j si sj eq
    have sq : (Nat.fib i)^2<(Nat.fib j)^2 := by omega
    have xy : Nat.fib i<Nat.fib j := by
      by_contra! bad
      exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left bad 2)) sq
    have order := square_gap (Nat.le_of_lt xy)
    obtain ⟨hi,hj⟩ := large_endpoint cut start xy (by omega)
    have row := (tab ⟨i,hi⟩ ⟨j,hj⟩).2
    simp only [Nat.fastFib_eq] at row
    have same : (Nat.fib i)^2%step=(Nat.fib j)^2%step := by rw [←eq]; simp [Nat.add_mod]
    have violation := row si sj sq same
    omega

#print axioms short_multiple_free
end A154258.SeparatedProgressions
