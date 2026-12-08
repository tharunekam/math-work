prelude
import PhysicalStrip
import DyadicClockPadding

namespace Rule30PhysicalStrip

open Rule30Idle (Bits step)
open Rule30Character (Signal)

def splice (s : Nat) (p q : Signal) : Signal := fun i => if i<s then p i else q (i-s)

theorem common_prefix (p q u v : Signal) (w : Nat) (x : Bits w) : ∀ n,
    (∀ i, i<n → p i=u i) → (∀ i, i<n → q i=v i) → evolve p q w x n=evolve u v w x n
  | 0,_,_ => rfl
  | n+1,h,k => by
    change step (p n) (q n) w (evolve p q w x n)=step (u n) (v n) w (evolve u v w x n)
    rw [h n (by omega),k n (by omega),common_prefix p q u v w x n (fun i hi => h i (by omega)) (fun i hi => k i (by omega))]

theorem concatenate (p q u v : Signal) (s w : Nat) (x : Bits w) :
    ∀ t, evolve (splice s p u) (splice s q v) w x (s+t) = evolve u v w (evolve p q w x s) t
  | 0 => common_prefix _ _ p q w x s (fun i hi => if_pos hi) (fun i hi => if_pos hi)
  | t+1 => by
    change step (splice s p u (s+t)) (splice s q v (s+t)) w (evolve _ _ w x (s+t)) =
      step (u t) (v t) w (evolve _ _ w _ t)
    rw [concatenate p q u v s w x t]
    simp [splice,show ¬ s+t<s by omega]

def attainable (w t : Nat) (f : Bits w → Bits w) : Prop :=
  ∃ p q : Signal, ∀ x, evolve p q w x t=f x

theorem attainable_comp {w t s : Nat} {f g : Bits w → Bits w}
    (hf : attainable w t f) (hg : attainable w s g) : attainable w (t+s) (g ∘ f) := by
  obtain ⟨p,q,hf⟩ := hf
  obtain ⟨u,v,hg⟩ := hg
  refine ⟨splice t p u,splice t q v,?_⟩
  intro x
  rw [concatenate,hf,hg]
  rfl

theorem repeat_idle {w T : Nat} (h : attainable w T id) : ∀ n, attainable w (n*T) id
  | 0 => by
    rw [Nat.zero_mul]
    exact ⟨(fun _ => false),(fun _ => false),fun _ => rfl⟩
  | n+1 => by
    rw [Nat.succ_mul]
    exact attainable_comp (repeat_idle h n) h

theorem all_late_block_lengths {w M L n : Nat} {f : Bits w → Bits w} (odd : L%2=1)
    (hl : attainable w (L*M) id) (he : attainable w (2^w*M) id)
    (hf : attainable w (n*M) f) : ∀ t, n+(2^w-1)*(L-1)≤t → attainable w (t*M) f := by
  intro t bound
  obtain ⟨a,b,rep⟩ := Rule30ClockPadding.dyadic_odd_coin L odd w (t-n) (by omega)
  have time : t=n+(a*L+b*2^w) := by omega
  rw [time,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  have pad := attainable_comp (repeat_idle hl a) (repeat_idle he b)
  exact attainable_comp (f:=f) (g:=id) hf pad

theorem constant_evolution (p q : Bool) (w : Nat) (x : Bits w) : ∀ t,
    evolve (fun _ => p) (fun _ => q) w x t = Rule30Idle.iter (step p q w) t x
  | 0 => rfl
  | t+1 => congrArg (step p q w) (constant_evolution p q w x t)

theorem dyadic_physical_idle (w M : Nat) : attainable w (2^w*M) id := by
  have h : attainable w (2^w) id := ⟨fun _ => false,fun _ => false,fun x =>
    (constant_evolution false false w x (2^w)).trans (Rule30Idle.constant_control_period false false w x)⟩
  rw [Nat.mul_comm]
  exact repeat_idle h M

#print axioms constant_evolution
#print axioms dyadic_physical_idle
#print axioms common_prefix
#print axioms concatenate
#print axioms attainable_comp
#print axioms repeat_idle
#print axioms all_late_block_lengths

end Rule30PhysicalStrip
