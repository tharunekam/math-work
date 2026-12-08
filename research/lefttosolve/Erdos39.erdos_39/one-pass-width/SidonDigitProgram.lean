prelude
import SidonReadOnce

namespace DenseSidon.ReadOnce

/-- A finite-state layered machine with an additive contribution for each digit.
The usual positional system is obtained by taking digit times place value. -/
structure DigitMachine (states radix : Nat) where
  initial : Fin states
  next : Nat → Fin states → Fin radix → Fin states
  accepting : Fin states → Prop
  cost : Nat → Fin radix → Nat

namespace DigitMachine

variable {states radix : Nat} (g : DigitMachine states radix)

def run (u : Nat → Fin radix) : Nat → Fin states
  | 0 => g.initial
  | t+1 => g.next t (run u t) (u t)

def total (u : Nat → Fin radix) : Nat → Nat
  | 0 => 0
  | t+1 => total u t + g.cost t (u t)

theorem total_mono (u : Nat → Fin radix) {i n : Nat} (h : i ≤ n) : g.total u i ≤ g.total u n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

def Recognizes (n x : Nat) : Prop :=
  ∃ u, g.accepting (g.run u n) ∧ g.total u n = x

/-- Accepted runs which meet at time i can exchange their future inputs. -/
theorem splice_runs (u v : Nat → Fin radix) {i n : Nat} (h : i ≤ n)
    (equal : g.run u i = g.run v i) (accept : g.accepting (g.run v n)) :
    g.Recognizes n (g.total u i + (g.total v n - g.total v i)) := by
  let w := fun t => if t < i then u t else v t
  have before : ∀ t, t ≤ i → g.run w t = g.run u t ∧ g.total w t = g.total u t := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨rfl,rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨ha,hb⟩ := ih (by omega)
      have hw : w t = u t := if_pos (by omega)
      exact ⟨by simp only [run,ha,hw],by simp only [total,hb,hw]⟩
  have after : ∀ t, i ≤ t →
      g.run w t = g.run v t ∧ g.total w t + g.total v i = g.total u i + g.total v t := by
    intro t ht
    induction ht with
    | refl =>
      obtain ⟨ha,hb⟩ := before i (Nat.le_refl _)
      exact ⟨ha.trans equal,by rw [hb]⟩
    | @step t ht ih =>
      obtain ⟨ha,hb⟩ := ih
      have hw : w t = v t := if_neg (Nat.not_lt_of_ge ht)
      exact ⟨by simp only [run,ha,hw],by simp only [total,hw]; omega⟩
  obtain ⟨ha,hb⟩ := after n h
  have nonneg := g.total_mono v h
  exact ⟨w, ha.symm ▸ accept, by omega⟩

/-- The exact edge-capacity injection for all distinct accepted integer values
of a concrete layered digit machine. -/
theorem sidon_injection (n : Nat)
    (sid : ∀ a b c d, g.Recognizes n a → g.Recognizes n b →
      g.Recognizes n c → g.Recognizes n d → a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)) :
    ∃ tag : {x // g.Recognizes n x} → Sum (Fin n × Fin states × Fin radix) (Fin states),
      ∀ u v, tag u = tag v → u = v := by
  let W := {x // g.Recognizes n x}
  let digits (x : W) := Classical.choose x.property
  have full (x : W) : g.total (digits x) n = x.val := (Classical.choose_spec x.property).2
  have good (x : W) : g.accepting (g.run (digits x) n) := (Classical.choose_spec x.property).1
  let P : Program W n states radix := {
    value := fun x => x.val
    faithful := Subtype.ext
    prefixValue := fun x i => g.total (digits x) (min i n)
    suffixValue := fun x i => x.val - g.total (digits x) (min i n)
    value_split := by
      intro x i
      have le := g.total_mono (digits x) (Nat.min_le_right i n)
      rw [full] at le
      omega
    start := fun _ => rfl
    finish := by intro x; simp [full]
    state := fun x i => g.run (digits x) (min i n)
    digit := fun x i => digits x i
    same_step := by
      intro x y i hs hd
      cases Nat.lt_or_ge i n with
      | inl h =>
        rw [Nat.min_eq_left (Nat.le_of_lt h)] at hs
        rw [Nat.min_eq_left (by omega)]
        simp only [run,hs,hd]
      | inr h => simpa only [Nat.min_eq_right h, Nat.min_eq_right (Nat.le_trans h (Nat.le_succ _))] using hs
    same_prefix_step := by
      intro x y i hs hd
      cases Nat.lt_or_ge i n with
      | inl h =>
        rw [Nat.min_eq_left (Nat.le_of_lt h)] at hs
        rw [Nat.min_eq_left (by omega)]
        simp only [total,hs,hd]
      | inr h => simpa only [Nat.min_eq_right h, Nat.min_eq_right (Nat.le_trans h (Nat.le_succ _))] using hs
    splice := by
      intro x y i eq
      have h := g.splice_runs (digits x) (digits y) (Nat.min_le_right i n) eq (good y)
      rw [full] at h
      exact ⟨⟨_,h⟩,rfl⟩ }
  exact inject_into_edges P (fun a b c d e => sid a.val b.val c.val d.val a.property b.property c.property d.property e)

#print axioms splice_runs
#print axioms sidon_injection

end DigitMachine
end DenseSidon.ReadOnce
