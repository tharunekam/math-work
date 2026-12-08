import lemmas.EdgeMultiplicativeRelation
import lemmas.ProjectiveMaskThreshold

namespace SquareAdditiveSearch.ProjectiveMasks

open SquareAdditiveSearch.Multiplicative

/-- A denominator block with its unsigned factor and its projective pattern. -/
structure Block where
  factor : Nat
  pattern : Nat

structure CycleScores where
  ab : Nat
  cd : Nat
  ac : Nat
  bd : Nat

def scores (e : Matching) (flipD flipC : Bool) (p : Nat) : CycleScores :=
  let a := p.testBit e.a
  let d := p.testBit e.b != flipD
  let b := p.testBit e.c
  let c := p.testBit e.d != flipC
  ⟨sameSide a b, sameSide c d, sameSide a c, sameSide b d⟩

def assigned (blocks : List Block) (mark : Nat → Nat) : Nat :=
  (blocks.map (fun t => t.factor ^ mark t.pattern)).prod

/-- Equality of total exponents in every block gives equality of the two
products of assigned factors; repetitions and unit blocks are permitted. -/
theorem pointwiseProducts (blocks : List Block) (a b c d : Nat → Nat)
    (marks : ∀ t ∈ blocks, a t.pattern + b t.pattern = c t.pattern + d t.pattern) :
    assigned blocks a * assigned blocks b = assigned blocks c * assigned blocks d := by
  induction blocks with
  | nil => rfl
  | cons t ts ih =>
    have thisMark := marks t (by simp)
    have here : t.factor ^ a t.pattern * t.factor ^ b t.pattern =
        t.factor ^ c t.pattern * t.factor ^ d t.pattern := by
      rw [← Nat.pow_add, thisMark, Nat.pow_add]
    have rest := ih (fun s hs => marks s (by simp [hs]))
    change (t.factor ^ a t.pattern * assigned ts a) * (t.factor ^ b t.pattern * assigned ts b) =
      (t.factor ^ c t.pattern * assigned ts c) * (t.factor ^ d t.pattern * assigned ts d)
    calc
      _ = (t.factor ^ a t.pattern * t.factor ^ b t.pattern) * (assigned ts a * assigned ts b) := by ac_rfl
      _ = _ := by rw [here, rest]; ac_rfl

/-- For common denominators it suffices to check the assigned plus-factor
products. The complementary factor products are forced by cancellation. -/
theorem fourEdgeDivisors {ab cd ac bd : Edge} {n d : Nat}
    (common : ab.den * cd.den = ac.den * bd.den)
    (assignedEqual : ab.a * cd.a = ac.a * bd.a) (reduced : n.Coprime d)
    (ratio : ab.plus * cd.plus * d = ac.plus * bd.plus * n) :
    n ∣ ab.gap * cd.gap ∧ d ∣ ac.gap * bd.gap := by
  have both : (ab.a*cd.a)*(ab.b*cd.b) = (ac.a*bd.a)*(ac.b*bd.b) := by
    calc
      _ = ab.den * cd.den := by unfold Edge.den; ac_rfl
      _ = ac.den * bd.den := common
      _ = _ := by unfold Edge.den; ac_rfl
  rw [assignedEqual] at both
  have other := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ac.aPos bd.aPos) both
  have bal : prod Edge.a [ab,cd] * prod Edge.b [ac,bd] =
      prod Edge.b [ab,cd] * prod Edge.a [ac,bd] := by
    simp only [prod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
    rw [assignedEqual, other, Nat.mul_comm]
  have cross : (prod Edge.plus [ab,cd] * prod Edge.den [ac,bd]) * d =
      (prod Edge.den [ab,cd] * prod Edge.plus [ac,bd]) * n := by
    simp only [prod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
    rw [common]
    calc
      _ = (ab.plus * cd.plus * d) * (ac.den * bd.den) := by ac_rfl
      _ = _ := by rw [ratio]; ac_rfl
  simpa [prod] using balancedReducedDivides [ab,cd] [ac,bd] reduced bal cross

/-- On any support with at most eight projective five-root patterns there
is one fixed switched cycle for all blocks. If the four rational edges have
the indicated plus assignments, its reduced ratio has the gap divisors
required by the four-cycle inversion test. -/
theorem supportEightDivisorLaw {lo hi : Nat} (hl : lo < 256) (hh : hi < 256)
    (small : (support lo hi).length ≤ 8) (blocks : List Block)
    (validBlocks : ∀ t ∈ blocks, t.pattern < 16 ∧ occupied lo hi t.pattern = true) :
    ∃ e : Matching, e.valid = true ∧ ∃ flipD flipC : Bool,
      let f := scores e flipD flipC
      ∀ (ab cd ac bd : Edge) (n d : Nat),
        ab.den * cd.den = ac.den * bd.den →
        ab.a = assigned blocks (fun p => (f p).ab) →
        cd.a = assigned blocks (fun p => (f p).cd) →
        ac.a = assigned blocks (fun p => (f p).ac) →
        bd.a = assigned blocks (fun p => (f p).bd) →
        n.Coprime d → ab.plus * cd.plus * d = ac.plus * bd.plus * n →
        n ∣ ab.gap * cd.gap ∧ d ∣ ac.gap * bd.gap := by
  obtain ⟨e,valid,flipD,flipC,pointwise⟩ := uniformFourCycle hl hh small
  refine ⟨e,valid,flipD,flipC,?_⟩
  intro f ab cd ac bd n d den hAB hCD hAC hBD co ratio
  apply fourEdgeDivisors den _ co ratio
  rw [hAB,hCD,hAC,hBD]
  apply pointwiseProducts
  intro t ht
  have good := validBlocks t ht
  exact pointwise t.pattern good.1 good.2

end SquareAdditiveSearch.ProjectiveMasks

#print axioms SquareAdditiveSearch.ProjectiveMasks.pointwiseProducts
#print axioms SquareAdditiveSearch.ProjectiveMasks.fourEdgeDivisors
#print axioms SquareAdditiveSearch.ProjectiveMasks.supportEightDivisorLaw
