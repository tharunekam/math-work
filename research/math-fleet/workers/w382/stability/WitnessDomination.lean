import IntervalSearch

/-! A set of 25 occupied sites determines the unique maximal extension W. -/

namespace Erdos142Interval90.WitnessStability
open FourTermInterval

def witness : Nat := 1146621549513124967184974775
def anchor : Nat := 1102694022702477571663365024
private def origins : List (Nat × Nat) := [(0,0), (0,0), (0,0), (3,2), (0,0), (0,0), (5,1), (0,0), (0,0), (0,0), (7,1), (5,2), (9,3), (13,25), (0,0), (0,0), (0,0), (17,16), (0,0), (5,14), (20,9), (21,8), (8,7), (23,22), (15,9), (25,4), (18,8), (9,18), (8,10), (0,0), (30,4), (15,16), (32,5), (0,0), (0,0), (35,14), (0,0), (0,0), (0,0), (15,24), (7,11), (29,4), (0,0), (43,2), (0,0), (0,0), (34,4), (0,0), (18,15), (0,0), (33,17), (45,2), (37,5), (29,8), (37,17), (47,8), (42,7), (37,10), (45,13), (59,4), (38,11), (61,2), (0,0), (0,0), (62,1), (0,0), (0,0), (0,0), (62,3), (63,2), (63,7), (0,0), (62,5), (0,0), (0,0), (63,4), (0,0), (0,0), (0,0), (63,8), (62,9), (33,16), (0,0), (65,6), (0,0), (0,0), (86,1), (0,0), (0,0), (0,0)]
private def start (j : Nat) := (origins[j]?.getD (0,0)).1
private def stride (j : Nat) := (origins[j]?.getD (0,0)).2
private def covered (j x : Nat) : Prop := x = j ∨ anchor.testBit x = true
private instance (j x : Nat) : Decidable (covered j x) := by unfold covered; infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem geometry : ∀ j : Fin 90, witness.testBit j.val = false →
    0 < stride j.val ∧ start j.val + 3 * stride j.val < 90 ∧
    covered j.val (start j.val) ∧ covered j.val (start j.val + stride j.val) ∧
    covered j.val (start j.val + 2 * stride j.val) ∧ covered j.val (start j.val + 3 * stride j.val) := by
  decide +kernel

theorem containment {s : Nat → Bool} (free : Free s 90)
    (present : ∀ i, i < 90 → anchor.testBit i = true → s i = true) (i : Nat) (hi : i < 90)
    (selected : s i = true) : witness.testBit i = true := by
  cases hw : witness.testBit i with
  | true => rfl
  | false =>
    obtain ⟨hd,within,p,q,r,t⟩ := geometry ⟨i,hi⟩ hw
    have forced (x : Nat) (hx : x < 90) (h : covered i x) : s x = true := by
      rcases h with same | required
      · simpa only [same] using selected
      · exact present x hx required
    exact (free (start i) (stride i) hd within (forced _ (by omega) p)
      (forced _ (by omega) q) (forced _ (by omega) r) (forced _ (by omega) t)).elim

private theorem count_mono {s v : Nat → Bool} (i n : Nat)
    (included : ∀ j, i ≤ j → j < i+n → s j = true → v j = true) :
    count s i n ≤ count v i n := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    have tail := ih (i+1) (fun j lo hi => included j (by omega) (by omega))
    have head := included i (by omega) (by omega)
    cases hs : s i <;> cases hv : v i <;> simp_all [count] <;> omega

theorem anchor_upper {s : Nat → Bool} (free : Free s 90)
    (present : ∀ i, i < 90 → anchor.testBit i = true → s i = true) : count s 0 90 ≤ 40 := by
  have bound := count_mono (s := s) (v := witness.testBit) 0 90
    (fun j _ hj => containment free present j hj)
  have weight : count witness.testBit 0 90 = 40 := by decide +kernel
  rwa [weight] at bound

private def valid := ∀ a : Fin 90, ∀ d : Fin 30, 0 < d.val → a.val+3*d.val<90 →
  ¬ (witness.testBit a.val = true ∧ witness.testBit (a.val+d.val) = true ∧
      witness.testBit (a.val+2*d.val) = true ∧ witness.testBit (a.val+3*d.val) = true)
private instance : Decidable valid := by unfold valid; infer_instance

theorem witness_free : Free witness.testBit 90 := by
  have checked : valid := by decide +kernel
  intro a d hd hi p q r t
  exact checked ⟨a,by omega⟩ ⟨d,by omega⟩ hd hi ⟨p,q,r,t⟩

theorem witness_size : count witness.testBit 0 90 = 40 := by decide +kernel

theorem anchor_attained : ∃ s : Nat → Bool, Free s 90 ∧
    (∀ i, i < 90 → anchor.testBit i = true → s i = true) ∧ count s 0 90 = 40 := by
  have contains : ∀ i : Fin 90, anchor.testBit i.val = true → witness.testBit i.val = true := by
    decide +kernel
  exact ⟨witness.testBit,witness_free,fun i hi => contains ⟨i,hi⟩,witness_size⟩

end Erdos142Interval90.WitnessStability
