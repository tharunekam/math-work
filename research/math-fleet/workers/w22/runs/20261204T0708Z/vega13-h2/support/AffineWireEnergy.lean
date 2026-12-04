import AffineWireLeaf
import CompactAffineLeaf

/-!
# A complete verified affine packet certifies a sparse half

The verifier consumes its policy and generator data from the actual bytes.
A positive scale clears the policy normalizations, and a radix bit budget
controls the packed quadratic comparison. Both may be chosen by an
untrusted procedure: positive weights, capacities, the no-carry bound and
the entire packed energy mask are independently checked. This version
accepts density-free certificates.
-/

namespace W22Vega13.AffineWireEnergy

open scoped BigOperators
open QuadraticCertificate AffineCodec AffineWireTree AffineWireLeaf

abbrev Settings := (ctx : Context 13) → Payload ctx.length → ℕ × ℕ

def policyAt {m : ℕ} (a : Policy m) (as : List (Policy m)) :
    Fin (as.length + 1) → Policy m := fun i => (a :: as).get i

def flatGoal (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (x : Fin 13 → ℝ) : Prop :=
  ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
    25 * AffineSelectors.energy R s ≤ 1

def nonemptyCheck {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) : Bool :=
  decide (∀ i, 0 < CompactAffineLeaf.mix sc (p i)) &&
    (CompactAffineLeaf.capOK f p && (CompactAffineLeaf.boundOK bits sc f p pt st &&
      CompactAffineLeaf.maskOK R bits sc f p pt st))

theorem nonempty_sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (x : Fin 13 → ℝ)
    (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (h : nonemptyCheck R bits sc f p pt st = true) : flatGoal R x := by
  obtain ⟨hp, rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc, rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨hg, hm⟩ := Bool.and_eq_true_iff.mp rest
  exact CompactAffineLeaf.sound R bits sc f p pt st (of_decide_eq_true hp) hc hg hm x hs hx hf

def verify (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (settings : Settings) : Verifier :=
  fun ctx p =>
  match p.policies with
  | [] => false
  | a :: as =>
      decide (densityWeight p = 0) &&
        nonemptyCheck R (settings ctx p).1 (settings ctx p).2 (formAt ctx)
          (policyAt a as) (products p) (squares p)

theorem verify_sound (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (settings : Settings)
    (ctx : Context 13) (p : Payload ctx.length) (h : verify R settings ctx p = true) :
    Solves ctx (flatGoal R) := by
  intro x hx hs hc
  cases hp : p.policies with
  | nil => simp [verify, hp] at h
  | cons a as =>
    rw [verify, hp] at h
    exact nonempty_sound R _ _ (formAt ctx) (policyAt a as) (products p) (squares p) x hs hx
      (formAt_nonneg ctx x hc) (Bool.and_eq_true_iff.mp h).2

def fixed (bits sc : ℕ) : Settings := fun _ _ => (bits, sc)

def commonScale {m : ℕ} (ps : List (Policy m)) : ℕ :=
  ps.foldl (fun z p => Nat.lcm z (p.denominator ^ 2)) 1

def automatic : Settings := fun ctx p =>
  let sc := commonScale p.policies
  match p.policies with
  | [] => (1, sc)
  | a :: as =>
    let P := policyAt a as
    let M := PackedAffineProgram.bound (fun i => (P i).denominator)
      (fun i => CompactAffineLeaf.mix sc (P i)) (fun i => (P i).matrix) (formAt ctx)
      (CompactAffineLeaf.mulProd sc (products p)) (CompactAffineLeaf.mulSq sc (squares p)) 0 0
    ((2*M).natAbs.log2 + 1, sc)

theorem packet_sparse_half (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (settings : Settings)
    (v : Version) (cell : Fin 32) (depth : ℕ) (ctx : Context 13) (bytes : Bytes)
    (h : checkPacket (handler (verify R settings)) v cell depth ctx bytes = true) :
    Solves ctx (flatGoal R) :=
  AffineWireLeaf.packet_sound (verify R settings) (flatGoal R) (verify_sound R settings)
    v cell depth ctx bytes h

#print axioms nonempty_sound
#print axioms verify_sound
#print axioms packet_sparse_half

end W22Vega13.AffineWireEnergy
