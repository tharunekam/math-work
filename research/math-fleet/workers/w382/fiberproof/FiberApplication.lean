import FiberResolution

namespace Erdos142Interval90.FiberApplication
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF

def validWord (fixed m : Nat) : Bool :=
  decide (count m.testBit 0 45 = 23) &&
    (List.range 45).all (fun i => !fixed.testBit i || m.testBit i)

private theorem agree_count {f g : Nat → Bool} (a n : Nat)
    (h : ∀ i, a ≤ i → i < a+n → f i = g i) : count f a n = count g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first := h a (by omega) (by omega)
    have tail := ih (a+1) (fun i lo hi => h i (by omega) (by omega))
    simp only [count,first,tail]

theorem cap_family {fixed : Nat} {words : List Nat}
    (ok : words.all (validWord fixed) = true)
    (upper : ∀ {s : Nat → Bool}, Free s 90 → Contains (part s 0) 45 fixed →
      count (part s 1) 0 45 < 18)
    {s : Nat → Bool} (free : Free s 90) (listed : mask (part s 0) 0 45 ∈ words) :
    count s 0 90 ≤ 40 := by
  let e := part s 0
  let m := mask e 0 45
  have shape := List.all_eq_true.mp ok m listed
  obtain ⟨height,incl⟩ := Bool.and_eq_true_iff.mp shape
  have mass : count m.testBit 0 45 = 23 := of_decide_eq_true height
  have read (i : Nat) (hi : i < 45) : m.testBit i = e i := by
    simpa only [m,Nat.zero_add] using mask_testBit e 0 45 i hi
  have sub : Contains e 45 fixed := by
    intro i hi on
    have bit := List.all_eq_true.mp incl i (List.mem_range.mpr hi)
    have bm : m.testBit i = true := by simpa [on] using bit
    exact (read i hi).symm.trans bm
  have even := agree_count (f:=m.testBit) (g:=e) 0 45 (fun i _ hi => read i hi)
  have odd := upper free sub
  have total := count_split s 0 45
  change count s 0 90 = count e 0 45 + count (part s 1) 0 45 at total
  omega

def finiteFree (m : Nat) := ∀ a : Fin 90, ∀ d : Fin 30,
  0 < d.val → a.val+3*d.val < 90 →
    ¬ (m.testBit a.val = true ∧ m.testBit (a.val+d.val) = true ∧
       m.testBit (a.val+2*d.val) = true ∧ m.testBit (a.val+3*d.val) = true)

instance (m : Nat) : Decidable (finiteFree m) := by unfold finiteFree; infer_instance

theorem lift_free {m : Nat} (h : finiteFree m) : Free m.testBit 90 := by
  intro a d hd hi p q r t
  exact h ⟨a,by omega⟩ ⟨d,by omega⟩ hd hi ⟨p,q,r,t⟩

#print axioms cap_family
#print axioms lift_free
end Erdos142Interval90.FiberApplication
