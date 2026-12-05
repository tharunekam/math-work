import Std

/-!
The numerical fixed-line constraints for an involution of a Steiner 2-(66,6,1)
geometry. The four counters group invariant lines by the number of fixed points
on them. The theorem takes the two double counts and the intersection bounds as
hypotheses. All finite arithmetic is checked by kernel reduction.
-/
namespace MO460505.FixedLines66

set_option maxRecDepth 200000
set_option maxHeartbeats 0

structure Population where
  n0 : Nat
  n2 : Nat
  n4 : Nat
  n6 : Nat
  deriving DecidableEq, Repr

/-- The number of unordered pairs of distinct elements of an n-element set. -/
def pairs (n : Nat) : Nat := n * (n - 1) / 2

/-- The least number of intersecting pairs counted from t*n incidences on f points,
    obtained when the point degrees differ by at most one. -/
def balancedIntersections (f t n : Nat) : Nat :=
  let q := t * n / f
  let r := t * n % f
  (f - r) * pairs q + r * pairs (q + 1)

/-- If a line of fixed size t exists, it fits in the fixed set. Lines of that
    size meet pairwise in at most one point, and the other lines contribute at
    most all the pairs outside this particular t-line. -/
def lineBounds (f t n otherPairs : Nat) : Prop :=
  n = 0 ∨ (t ≤ f ∧ balancedIntersections f t n ≤ pairs n ∧ otherPairs ≤ pairs (f - t))

instance (f t n k : Nat) : Decidable (lineBounds f t n k) := by
  unfold lineBounds
  infer_instance

/-- The hypotheses use the fixed-pair count, the count of swapped point pairs,
    the at-most-twelve fixed points off a line containing a swapped pair, and
    the three fixed-line intersection bounds. A two-point line has no forced
    outside pairs relative to another line, since binom(2-1,2)=0. -/
def Feasible (f : Nat) (p : Population) : Prop :=
  f % 2 = 0 ∧
  p.n2 + 6*p.n4 + 15*p.n6 = pairs f ∧
  3*p.n0 + 2*p.n2 + p.n4 = (66-f)/2 ∧
  (p.n0 = 0 ∨ f ≤ 12) ∧ (p.n2 = 0 ∨ f ≤ 14) ∧ (p.n4 = 0 ∨ f ≤ 16) ∧
  lineBounds f 2 p.n2 (3*p.n4 + 10*p.n6) ∧
  lineBounds f 4 p.n4 (3*(p.n4-1) + 10*p.n6) ∧
  lineBounds f 6 p.n6 (3*p.n4 + 10*(p.n6-1))

instance (f : Nat) (p : Population) : Decidable (Feasible f p) := by
  unfold Feasible
  infer_instance

def populations : Nat → List Population
  | 0 => [⟨11,0,0,0⟩]
  | 2 => [⟨10,1,0,0⟩]
  | 4 => [⟨10,0,1,0⟩]
  | 6 => [⟨0,15,0,0⟩, ⟨10,0,0,1⟩]
  | 8 => [⟨1,13,0,1⟩]
  | _ => []

private def recover (f c d : Nat) : Population :=
  let b := pairs f - 6*c - 15*d
  ⟨((66-f)/2 - 2*b - c)/3, b, c, d⟩

private theorem pairBound : ∀ f : Fin 17, pairs f.val ≤ 120 := by
  decide +kernel

private theorem census : ∀ (f : Fin 17) (c : Fin 21) (d : Fin 9),
    let p := recover f.val c.val d.val
    Feasible f.val p → p ∈ populations f.val ∧ f.val ≤ 8 ∧ (f.val = 8 → p = ⟨1,13,0,1⟩) := by
  decide +kernel

/-- Complete classification of the necessary fixed-line populations, allowing
    natural-valued inputs with no separate upper bound on any line counter. -/
theorem classifyPopulation (f : Nat) (p : Population) (bound : f ≤ 16) (ok : Feasible f p) :
    p ∈ populations f ∧ f ≤ 8 ∧ (f = 8 → p = ⟨1,13,0,1⟩) := by
  cases p with
  | mk a b c d =>
    have pairEq : b + 6*c + 15*d = pairs f := ok.2.1
    have mateEq : 3*a + 2*b + c = (66-f)/2 := ok.2.2.1
    have total : pairs f ≤ 120 := pairBound ⟨f, by omega⟩
    have hc : c < 21 := by omega
    have hd : d < 9 := by omega
    have recoverB : pairs f - 6*c - 15*d = b := by omega
    have recoverA : ((66-f)/2 - 2*b - c)/3 = a := by omega
    have recovered : recover f c d = ⟨a,b,c,d⟩ := by simp [recover, recoverB, recoverA]
    have result := census ⟨f, by omega⟩ ⟨c, hc⟩ ⟨d, hd⟩
    change Feasible f (recover f c d) → recover f c d ∈ populations f ∧ f ≤ 8 ∧
      (f = 8 → recover f c d = ⟨1,13,0,1⟩) at result
    rw [recovered] at result
    exact result ok

/-- Eight fixed points force a six-fixed-point line and exclude a four-fixed-point line. -/
theorem eightFixed (p : Population) (ok : Feasible 8 p) : p = ⟨1,13,0,1⟩ :=
  (classifyPopulation 8 p (by decide) ok).2.2 rfl

#print axioms classifyPopulation
#print axioms eightFixed

end MO460505.FixedLines66
