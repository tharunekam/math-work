import WordForbidden

namespace FourTermInterval.DensitySweep.WordResolution

structure Clause where
  pos : Nat
  neg : Nat
  deriving DecidableEq

def Holds (s : Nat → Bool) (c : Clause) : Prop :=
  (∀ i, c.pos.testBit i = true → s i = false) →
  (∀ i, c.neg.testBit i = true → s i = true) → False

def resolve (p : Nat) (plus minus : Clause) : Clause :=
  ⟨clearWord plus.pos (2^p) ||| minus.pos, plus.neg ||| clearWord minus.neg (2^p)⟩

private theorem aside {word i p : Nat} (bit : word.testBit i = true) (other : p ≠ i) :
    (clearWord word (2^p)).testBit i = true := clearWord_keeps bit (Nat.testBit_two_pow_of_ne other)

theorem resolve_sound {s : Nat → Bool} (p : Nat) {plus minus : Clause}
    (hp : Holds s plus) (hm : Holds s minus) : Holds s (resolve p plus minus) := by
  intro pos neg
  cases v : s p with
  | false =>
    apply hp
    · intro i hi
      by_cases eq : p=i
      · exact eq ▸ v
      · apply pos
        simp only [resolve,Nat.testBit_or,Bool.or_eq_true]
        exact Or.inl (aside hi eq)
    · intro i hi
      apply neg
      simp [resolve,Nat.testBit_or,hi]
  | true =>
    apply hm
    · intro i hi
      apply pos
      simp [resolve,Nat.testBit_or,hi]
    · intro i hi
      by_cases eq : p=i
      · exact eq ▸ v
      · apply neg
        simp only [resolve,Nat.testBit_or,Bool.or_eq_true]
        exact Or.inr (aside hi eq)

def weaker (small large : Clause) : Bool :=
  decide (small.pos &&& large.pos = small.pos ∧ small.neg &&& large.neg = small.neg)

private theorem subset_bits {a b : Nat} (h : a &&& b=a) {i : Nat} (bit : a.testBit i=true) :
    b.testBit i=true := by
  have hit := congrArg (fun m : Nat => m.testBit i) h
  simpa [Nat.testBit_and,bit] using hit

theorem weaken_sound {s : Nat → Bool} {small large : Clause}
    (good : Holds s small) (test : weaker small large=true) : Holds s large := by
  obtain ⟨p,n⟩ := of_decide_eq_true test
  intro x y
  exact good (fun i hi => x i (subset_bits p hi)) (fun i hi => y i (subset_bits n hi))

structure Fact (pre : (Nat → Bool) → Prop) where
  clause : Clause
  justified : ∀ s, pre s → Holds s clause

structure Step (pre : (Nat → Bool) → Prop) where
  pivot : Nat
  positive : Bool
  reason : Fact pre

def chain {pre} (start : Clause) : List (Step pre) → Clause
  | [] => start
  | q::qs => chain (if q.positive then resolve q.pivot q.reason.clause start
                     else resolve q.pivot start q.reason.clause) qs

private theorem chain_sound {pre} (s : Nat → Bool) (hp : pre s) (qs : List (Step pre))
    (c : Clause) (hc : Holds s c) : Holds s (chain c qs) := by
  induction qs generalizing c with
  | nil => exact hc
  | cons q qs ih =>
    simp only [chain]
    apply ih
    split
    · exact resolve_sound _ (q.reason.justified s hp) hc
    · exact resolve_sound _ hc (q.reason.justified s hp)

def learned {pre} (target : Clause) (start : Fact pre) (trail : List (Step pre))
    (test : weaker (chain start.clause trail) target = true) : Fact pre :=
  ⟨target, fun s hp => weaken_sound (chain_sound s hp trail _ (start.justified s hp)) test⟩

theorem contradiction {pre : (Nat → Bool) → Prop} (proof : Fact pre) (empty : proof.clause = ⟨0,0⟩) :
    ∀ s, ¬pre s := by
  intro s h
  have bad := proof.justified s h
  rw [empty] at bad
  exact bad (by simp) (by simp)

#print axioms learned
#print axioms contradiction
end FourTermInterval.DensitySweep.WordResolution
