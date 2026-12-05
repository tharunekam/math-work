import W51PhaseWindow
import W51GateLanguage

/-! A least Boolean clock of period p is recognizable from its first
p-1 bits at every rotation. Equal such blocks have the same last bit
by constancy of the number of black ticks in a whole period. -/

namespace W51.ClockRecognition
open W51.GateLanguage

/-- The center colors through lag L distinguish all phases. -/
def Distinguishes (b : Nat → Bool) (N p L : Nat) : Prop :=
  ∀ r q : Fin p, (∀ j, j≤L → b (N+r.val+j)=b (N+q.val+j)) → r=q

private def weight (b : Nat → Bool) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => weight b t n+(b (t+n)).toNat

private theorem slide (b : Nat → Bool) (t n : Nat) :
    weight b (t+1) n+(b t).toNat=weight b t n+(b (t+n)).toNat := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    simp only [weight,show t+1+n=t+(n+1) by omega]
    omega

private theorem same_weight (b : Nat → Bool) (N p : Nat) (clock : Repeats b N p) (u : Nat) :
    weight b (N+u) p=weight b N p := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have h := slide b (N+u) p
    rw [clock (N+u) (by omega)] at h
    change weight b ((N+u)+1) p=weight b N p
    omega

private theorem weight_ext (b : Nat → Bool) (t u n : Nat)
    (h : ∀ j, j<n → b (t+j)=b (u+j)) : weight b t n=weight b u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight,weight,ih (fun j hj => h j (by omega)),h n (by omega)]

private theorem all_lags (b : Nat → Bool) (N p : Nat) (hp : 0<p) (clock : Repeats b N p)
    (r q : Nat) (short : ∀ j, j<p → b (N+r+j)=b (N+q+j)) (j : Nat) :
    b (N+r+j)=b (N+q+j) := by
  induction j using Nat.strongRecOn
  rename_i j ih
  by_cases small : j<p
  · exact short j small
  · let a := j-p
    have before := ih a (by dsimp [a]; omega)
    have l := clock (N+r+a) (by omega)
    have m := clock (N+q+a) (by omega)
    rw [show N+r+a+p=N+r+j by dsimp [a]; omega] at l
    rw [show N+q+a+p=N+q+j by dsimp [a]; omega] at m
    exact l.trans (before.trans m.symm)

private theorem smaller_period (b : Nat → Bool) (N p r q : Nat)
    (clock : Repeats b N p) (hr : r<p) (less : r<q)
    (agree : ∀ j, b (N+r+j)=b (N+q+j)) : Repeats b N (q-r) := by
  intro t ht
  let j := t+p-(N+r)
  have h := agree j
  rw [show N+r+j=t+p by dsimp [j]; omega,
      show N+q+j=(t+(q-r))+p by dsimp [j]; omega] at h
  exact (clock (t+(q-r)) (by omega)).symm.trans (h.symm.trans (clock t ht))

/-- The p rotations of a word of least period p≥2 are distinguished
by the first p-1 readings, including the reading at the phase itself. -/
theorem least_clock (b : Nat → Bool) (N p : Nat) (hp : 2≤p) (clock : Repeats b N p)
    (least : ∀ q, 0<q → q<p → ¬ Repeats b N q) : Distinguishes b N p (p-2) := by
  intro r q observations
  let m := p-1
  have len : m+1=p := by dsimp [m]; omega
  have head := weight_ext b (N+r.val) (N+q.val) m (fun j hj => observations j (by dsimp [m] at hj; omega))
  have total : weight b (N+r.val) (m+1)=weight b (N+q.val) (m+1) := by
    rw [len]
    exact (same_weight b N p clock r.val).trans (same_weight b N p clock q.val).symm
  simp only [weight,head] at total
  have last : b (N+r.val+m)=b (N+q.val+m) := by
    have bits := Nat.add_left_cancel total
    cases a : b (N+r.val+m) <;> cases c : b (N+q.val+m) <;> simp_all
  have agree (j : Nat) : b (N+r.val+j)=b (N+q.val+j) := by
    apply all_lags b N p (by omega) clock r.val q.val _ j
    intro i hi
    by_cases e : i=m
    · simpa only [e] using last
    · exact observations i (by dsimp [m] at e; omega)
  apply Fin.ext
  by_cases equal : r.val=q.val
  · exact equal
  · have hr := r.isLt
    have hq := q.isLt
    by_cases less : r.val<q.val
    · exact False.elim ((least (q.val-r.val) (by omega) (by omega))
          (smaller_period b N p r.val q.val clock hr less agree))
    · exact False.elim ((least (r.val-q.val) (by omega) (by omega))
          (smaller_period b N p q.val r.val clock hq (by omega) (fun j => (agree j).symm)))

/-- One black tick in each period realizes the worst-case recognition delay. -/
def spike (p t : Nat) : Bool := decide (t%p=0)

theorem spike_sharp (p : Nat) (hp : 3≤p) :
    Repeats (spike p) 0 p ∧ (∀ q, 0<q → q<p → ¬ Repeats (spike p) 0 q) ∧
      ¬ Distinguishes (spike p) 0 p (p-3) := by
  refine ⟨?_,?_,?_⟩
  · intro t _; simp [spike,Nat.add_mod_right]
  · intro q positive small clock
    have atZero := clock 0 (by omega)
    simp [spike,Nat.mod_eq_of_lt small,Nat.ne_of_gt positive] at atZero
  · intro resolves
    let r : Fin p := ⟨1,by omega⟩
    let q : Fin p := ⟨2,by omega⟩
    have eq : r=q := by
      apply resolves
      intro j hj
      change decide ((1+j)%p=0)=decide ((2+j)%p=0)
      rw [Nat.mod_eq_of_lt (show 1+j<p by omega),Nat.mod_eq_of_lt (show 2+j<p by omega)]
      simp only [decide_eq_false (show ¬ 1+j=0 by omega),decide_eq_false (show ¬ 2+j=0 by omega)]
    have impossible := congrArg (fun a : Fin p => a.val) eq
    change 1=2 at impossible
    contradiction

#print axioms spike
#print axioms spike_sharp
#print axioms Distinguishes
#print axioms least_clock
end W51.ClockRecognition
