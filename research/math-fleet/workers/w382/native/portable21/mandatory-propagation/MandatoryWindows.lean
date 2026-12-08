import MandatoryLookup
import MandatoryPropagation

namespace Erdos142Interval90.MandatoryWindows
open FourTermInterval FourTermInterval.GroupedMask Erdos142Interval90.PhysicalScore
open Erdos142Interval90.MandatoryLookup Erdos142Interval90.MandatoryCapacity
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.ImplicitTwelve

/-- Project a short arithmetic interval onto its physical sites. -/
structure Frame where
  width : Nat
  allowed : Nat
  site : Nat → Nat

def population (v : Frame) (s : Nat → Bool) := count (fun i=>s (v.site i)) 0 v.width

def Valid (v : Frame) (s : Nat → Bool) : Prop :=
  v.width ≤ 23 ∧ v.allowed < 2^23 ∧ Free (fun i=>s (v.site i)) v.width ∧
  (∀ i<v.width,v.site i<90) ∧ (∀ i<v.width,s (v.site i)=true → v.allowed.testBit i=true)

def scatter (site : Nat → Nat) (word : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => scatter site word i ||| (if word.testBit i then 2^(site i) else 0)

private theorem scatter_known {s : Nat → Bool} (site : Nat → Nat) (m n : Nat)
    (proven : ∀ i<n,m.testBit i=true → site i<90 ∧ s (site i)=true) :
    Known s (scatter site m n) := by
  induction n with
  | zero => intro j hit; simp [scatter] at hit
  | succ n ih =>
    intro j hit
    rw [scatter,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with before | last
    · exact ih (fun i hi on=>proven i (by omega) on) j before
    · cases bit : m.testBit n
      · simp [bit] at last
      · have same : site n=j := by simpa [bit,Nat.testBit_two_pow] using last
        subst j
        exact proven n (by omega) bit

def sites (v : Frame) := scatter v.site (word v.allowed) v.width

theorem frame_sound (v : Frame) {s : Nat → Bool} (valid : Valid v s) :
    population v s ≤ cap23 v.allowed ∧
      (population v s=cap23 v.allowed → Known s (sites v)) := by
  obtain ⟨small,within,frameFree,inside,available⟩ := valid
  let t := fun i=>decide (i<v.width) && s (v.site i)
  have legal : Free t 23 := by
    intro a d pos _ h p q r
    simp only [t,Bool.and_eq_true,decide_eq_true_eq] at h p q r
    exact frameFree a d pos r.1 h.2 p.2 q.2 r.2
  have allowed : ∀ i<23,t i=true → v.allowed.testBit i=true := by
    intro i _ on
    simp only [t,Bool.and_eq_true,decide_eq_true_eq] at on
    exact available i on.1 on.2
  have bound := cap23_upper v.allowed within t legal allowed
  have same : count t 0 v.width=population v s := by
    apply count_agree
    intro i _ hi
    simp [t,show i<v.width by omega]
  have pieces := count_append t 0 v.width (23-v.width)
  rw [show v.width+(23-v.width)=23 by omega,Nat.zero_add] at pieces
  constructor
  · omega
  · intro saturated
    have full : count t 0 23=cap23 v.allowed := by omega
    apply scatter_known
    intro i hi mark
    have picked := word_mandatory t v.allowed i (by omega) within legal allowed full mark
    exact ⟨inside i hi,(Bool.and_eq_true.mp picked).2⟩

/-- A counterexample exceeding goal saturates both bounds when their sum is exactly goal+1. -/
def pairSites (a b : Frame) (goal : Nat) : Nat :=
  if cap23 a.allowed + cap23 b.allowed = goal+1 then sites a ||| sites b else 0

theorem pair_known {s : Nat → Bool} (a b : Frame) (goal : Nat) (va : Valid a s) (vb : Valid b s)
    (cover : count s 45 45=population a s+population b s) (counter : goal<count s 45 45) :
    Known s (pairSites a b goal) := by
  have first := frame_sound a va
  have second := frame_sound b vb
  have upperA := first.1
  have upperB := second.1
  by_cases tight : cap23 a.allowed+cap23 b.allowed=goal+1
  · rw [pairSites,if_pos tight]
    exact combine_known (first.2 (by omega)) (second.2 (by omega))
  · rw [pairSites,if_neg tight]
    intro j hit
    simp at hit

end Erdos142Interval90.MandatoryWindows
