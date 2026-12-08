module
prelude
public import Eleven5471Arithmetic
import all Eleven5471Arithmetic
import all Init.Data.List.BasicAux
import Eleven5471Anchor0
import Eleven5471Anchor1
import Eleven5471Anchor2
import Eleven5471Anchor3
import Eleven5471Anchor4
import Eleven5471Anchor5
@[expose] public section
namespace Erdos132.ElevenHexTrials
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem independent (a b c : Fin 6) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    0<gram (a.val+1) (b.val+1) (c.val+1) := by
  have check : ∀a b c : Fin 6,a≠b → a≠c → b≠c → 0<gram (a.val+1) (b.val+1) (c.val+1) := by decide +kernel
  exact check a b c ab ac bc

private theorem fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i, P i := by
  rintro ⟨i,hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | k+6, h => omega

theorem singleton (a b c : Fin 6) (u v w : Fin 3) (ab : a≠b) (ac : a≠c) (bc : b≠c) : trial a b c u v w := by
  have all : ∀ a b c : Fin 6, a≠b → a≠c → b≠c → ∀ u v w : Fin 3, trial a b c u v w := by
    apply fin6
    · apply fin6
      · intro c ab
        exact (ab rfl).elim
      · intro c _ ac bc
        exact singleton_0_1 c ac bc
      · intro c _ ac bc
        exact singleton_0_2 c ac bc
      · intro c _ ac bc
        exact singleton_0_3 c ac bc
      · intro c _ ac bc
        exact singleton_0_4 c ac bc
      · intro c _ ac bc
        exact singleton_0_5 c ac bc
    · apply fin6
      · intro c _ ac bc
        exact singleton_1_0 c ac bc
      · intro c ab
        exact (ab rfl).elim
      · intro c _ ac bc
        exact singleton_1_2 c ac bc
      · intro c _ ac bc
        exact singleton_1_3 c ac bc
      · intro c _ ac bc
        exact singleton_1_4 c ac bc
      · intro c _ ac bc
        exact singleton_1_5 c ac bc
    · apply fin6
      · intro c _ ac bc
        exact singleton_2_0 c ac bc
      · intro c _ ac bc
        exact singleton_2_1 c ac bc
      · intro c ab
        exact (ab rfl).elim
      · intro c _ ac bc
        exact singleton_2_3 c ac bc
      · intro c _ ac bc
        exact singleton_2_4 c ac bc
      · intro c _ ac bc
        exact singleton_2_5 c ac bc
    · apply fin6
      · intro c _ ac bc
        exact singleton_3_0 c ac bc
      · intro c _ ac bc
        exact singleton_3_1 c ac bc
      · intro c _ ac bc
        exact singleton_3_2 c ac bc
      · intro c ab
        exact (ab rfl).elim
      · intro c _ ac bc
        exact singleton_3_4 c ac bc
      · intro c _ ac bc
        exact singleton_3_5 c ac bc
    · apply fin6
      · intro c _ ac bc
        exact singleton_4_0 c ac bc
      · intro c _ ac bc
        exact singleton_4_1 c ac bc
      · intro c _ ac bc
        exact singleton_4_2 c ac bc
      · intro c _ ac bc
        exact singleton_4_3 c ac bc
      · intro c ab
        exact (ab rfl).elim
      · intro c _ ac bc
        exact singleton_4_5 c ac bc
    · apply fin6
      · intro c _ ac bc
        exact singleton_5_0 c ac bc
      · intro c _ ac bc
        exact singleton_5_1 c ac bc
      · intro c _ ac bc
        exact singleton_5_2 c ac bc
      · intro c _ ac bc
        exact singleton_5_3 c ac bc
      · intro c _ ac bc
        exact singleton_5_4 c ac bc
      · intro c ab
        exact (ab rfl).elim
  exact all a b c ab ac bc u v w

theorem fresh (k : Fin 12) (m : Fin 7)
    (unique : ∀j : Fin 7,j≠m → d k.val j.val<d k.val m.val) :
    d k.val m.val=9 ∧ ∃j : Fin 7,d k.val j.val=7 := by
  have check : ∀k : Fin 12,∀m : Fin 7,
      (∀j : Fin 7,j≠m → d k.val j.val<d k.val m.val) →
        d k.val m.val=9 ∧ ∃j : Fin 7,d k.val j.val=7 := by decide +kernel
  exact check k m unique

theorem fixed (u v w : Fin 5) : fixedTrial u v w := by
  have check : ∀u v w : Fin 5,fixedTrial u v w := by unfold fixedTrial; decide +kernel
  exact check u v w

theorem same_part (a b : Fin 6) (same : part a=part b) (c : Fin 5) :
    delta (large a.val) (large b.val)≠palette c := by
  have check : ∀a b : Fin 6,part a=part b → ∀c : Fin 5,
      delta (large a.val) (large b.val)≠palette c := by decide +kernel
  exact check a b same c

end Erdos132.ElevenHexTrials
#print axioms Erdos132.ElevenHexTrials.independent

#print axioms Erdos132.ElevenHexTrials.singleton

#print axioms Erdos132.ElevenHexTrials.fresh

#print axioms Erdos132.ElevenHexTrials.fixed

#print axioms Erdos132.ElevenHexTrials.same_part

