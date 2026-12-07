import W51CombFront
namespace W51.CanonicalComb

def state (table : Nat → Nat) (i : Nat) := table i % (2^19)
def delay (table : Nat → Nat) (i : Nat) := table i / (2^19)

def Checked (table : Nat → Nat) (i : Nat) : Prop :=
  forward (7*i) (state table i) 7 = state table ((i+1)%1024) ∧ delay table i ≤ 17 ∧
  (delay table i=17 ↔ i=202 ∨ i=586) ∧ (∀ j : Fin 19, j.val ≤ delay table i →
    ((clock (7*i+j.val)=true ∧ (after (7*i) (state table i) j.val).testBit 0=clock (7*i+j.val+1)) ↔
      j.val = delay table i))

instance (table : Nat → Nat) (i : Nat) : Decidable (Checked table i) := by
  unfold Checked
  infer_instance

theorem sample_cycle (table : Nat → Nat) (start : state table 0=0)
    (all : ∀ i < 1024, Checked table i) (q : Nat) :
    moving (7*q)=state table (q%1024) := by
  induction q with
  | zero => exact start.symm
  | succ q ih =>
    rw [show 7*(q+1)=7*q+7 by omega,moving_add,ih]
    have timing := forward_congr (7*q) (7*(q%1024)) (state table (q%1024)) 7 (by omega) (by omega)
    rw [timing,(all (q%1024) (by omega)).1]
    rw [show (q%1024+1)%1024=(q+1)%1024 by omega]

theorem first_from_certificate (table : Nat → Nat) (start : state table 0=0)
    (all : ∀ i < 1024, Checked table i) (q : Nat) (u : Nat → Nat → Bool)
    (law : Law u) (init : ∀ j, u 0 j=seed q j) :
    FirstHit u (7*q+delay table (q%1024)) := by
  let i := q%1024
  have verified := all i (by dsimp [i];omega)
  have fit (j : Nat) (small : j<19) : u (7*q) j=(state table i).testBit j := by
    rw [joined u law q init j small,sample_cycle table start all]
  have at_time (k : Nat) (hk : k≤delay table i) :
      Hit u (7*q+k) ↔ k=delay table i := by
    have short : k<19 := by have bd := verified.2.1;omega
    have head := after_sound u law (7*q) (state table i) fit k 0 (by omega)
    have p : after (7*q) (state table i) k=after (7*i) (state table i) k := by
      apply after_congr
      dsimp [i]
      omega
    rw [p] at head
    have a : clock (7*q+k)=clock (7*i+k) := by
      simp only [clock,show (7*q+k)%2=(7*i+k)%2 by dsimp [i];omega]
    have b : clock (7*q+k+1)=clock (7*i+k+1) := by
      simp only [clock,show (7*q+k+1)%2=(7*i+k+1)%2 by dsimp [i];omega]
    simpa only [Hit,a,b,head] using verified.2.2.2 ⟨k,short⟩ hk
  constructor
  · exact (at_time _ (Nat.le_refl _)).mpr rfl
  · intro t prev
    by_cases early : t<7*q
    · exact no_hit_before u law (7*q) (fun j h => (init j).trans (seed_prefix q j h)) t early
    · let k := t-7*q
      have step : t=7*q+k := by dsimp [k];omega
      have lt : k<delay table i := by dsimp [i,k];omega
      rw [step]
      exact fun hit => (Nat.ne_of_lt lt) ((at_time k (Nat.le_of_lt lt)).mp hit)

def western (r : Nat → Bool) : Nat → Nat → Bool
  | 0,j => r j
  | t+1,0 => W51.Rule30Line.rule (western r t 1) (western r t 0) (clock t)
  | t+1,j+1 => W51.Rule30Line.rule (western r t (j+2)) (western r t (j+1)) (western r t j)

theorem western_law (r : Nat → Bool) : Law (western r) := ⟨fun _ => rfl,fun _ _ => rfl⟩

#print axioms sample_cycle
#print axioms first_from_certificate
end W51.CanonicalComb
