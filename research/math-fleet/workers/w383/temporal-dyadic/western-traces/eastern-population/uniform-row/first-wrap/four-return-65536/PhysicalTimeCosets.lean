prelude
import PhysicalClockPrograms
import DrivenMapNormal

namespace Rule30PhysicalStrip

open Rule30Idle (Bits step iter)
open Rule30Control (Gate All action word)
open Rule30PhysicalMask (all_driven_maps_are_legal)

def quietMap (w n : Nat) : Bits w → Bits w := iter (step false false w) n

theorem quiet_attainable (w n : Nat) : attainable w n (quietMap w n) :=
  ⟨fun _ => false,fun _ => false,fun x => constant_evolution false false w x n⟩

def legalMap (w : Nat) (g : Bits w → Bits w) : Prop :=
  ∃ gs : List Gate, All (Gate.valid w) gs ∧ ∀ x, g x=action w (word gs) x

theorem legal_at_multiple (r n w : Nat) (hw : w≤2*2^r) (g : Bits w → Bits w)
    (h : attainable w (2^r*n) g) : legalMap w g := by
  obtain ⟨p,q,he⟩ := h
  obtain ⟨gs,hg,hv⟩ := all_driven_maps_are_legal r n w hw p q
  exact ⟨gs,hg,fun x => (he x).symm.trans (hv x)⟩

/-- At every elapsed time the residual map is a legal normalized map, even
before all such maps can actually be reached. -/
theorem actual_clock_coset (r n w s K : Nat) (hw : w≤2*2^r)
    (hk : 2^r*K=2^w) (hs : s≤2^w) (f : Bits w → Bits w)
    (hf : attainable w (2^r*n+s) f) :
    ∃ g, legalMap w g ∧ f=quietMap w s ∘ g := by
  let g := quietMap w (2^w-s) ∘ f
  have hre : (2^r*n+s)+(2^w-s)=2^r*(n+K) := by rw [Nat.mul_add,hk]; omega
  have hreal := attainable_comp hf (quiet_attainable w (2^w-s))
  rw [hre] at hreal
  refine ⟨g,legal_at_multiple r (n+K) w hw g hreal,?_⟩
  funext x
  change f x=iter (step false false w) s (iter (step false false w) (2^w-s) (f x))
  rw [←Rule30Idle.iter_add,show 2^w-s+s=2^w by omega,Rule30Idle.constant_control_period]

/-- If normalized programs fill every legal map from N onwards, the same N
gives the complete physically attained coset at every residual time. -/
theorem late_clock_coset (r n w s K N : Nat) (hw : w≤2*2^r)
    (hk : 2^r*K=2^w) (hs : s≤2^w) (hn : N≤n)
    (complete : ∀ t, N≤t → ∀ g, legalMap w g → attainable w (2^r*t) g)
    (f : Bits w → Bits w) :
    attainable w (2^r*n+s) f ↔ ∃ g, legalMap w g ∧ f=quietMap w s ∘ g := by
  constructor
  · exact actual_clock_coset r n w s K hw hk hs f
  · rintro ⟨g,hg,rfl⟩
    exact attainable_comp (complete n hn g hg) (quiet_attainable w s)

#print axioms quiet_attainable
#print axioms legal_at_multiple
#print axioms actual_clock_coset
#print axioms late_clock_coset

end Rule30PhysicalStrip
