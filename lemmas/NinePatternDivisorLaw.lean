import lemmas.LocalFourCycle
import lemmas.NinePatternRelations

namespace SquareAdditiveSearch.NinePatterns

open ProjectiveMasks Multiplicative

/-- If useOpposite is true, a prime selects the plus numerator when the two
signed roots have opposite residues. This is the convention for an odd
denominator prime. Both choices give the same balance for equal-length lists. -/
def blockMark (useOpposite : Bool) (switches p i : Nat) : Nat :=
  let z := edgeMark (p ^^^ switches) i
  if useOpposite then 1-z else z

private theorem bitBounded (p i : Nat) : edgeMark p i ≤ 1 := by
  have bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  exact bound _

private theorem complementary (xs : List Nat) (sw p : Nat) :
    (xs.map (blockMark true sw p)).sum + sideSum xs (p ^^^ sw) = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (1-edgeMark (p ^^^ sw) i + (xs.map (blockMark true sw p)).sum) +
      (edgeMark (p ^^^ sw) i + sideSum xs (p ^^^ sw)) = xs.length+1
    have h := bitBounded (p ^^^ sw) i
    omega

/-- Every equality of the checked same-side counts holds for the
opposite-side counts as well if the two edge sets have equal length. -/
theorem markBalance (pos neg : List Nat) (len : pos.length = neg.length) (sw p : Nat)
    (same : sideSum pos (p ^^^ sw) = sideSum neg (p ^^^ sw)) (useOpposite : Bool) :
    (pos.map (blockMark useOpposite sw p)).sum = (neg.map (blockMark useOpposite sw p)).sum := by
  cases useOpposite with
  | false => exact same
  | true =>
    have a := complementary pos sw p
    have b := complementary neg sw p
    omega

private theorem assignedAdd (blocks : List Block) (f g : Nat → Nat) :
    assigned blocks (fun p => f p+g p) = assigned blocks f * assigned blocks g := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    change b.factor ^ (f b.pattern+g b.pattern) * assigned bs (fun p => f p+g p) =
      (b.factor ^ f b.pattern * assigned bs f) * (b.factor ^ g b.pattern * assigned bs g)
    rw [Nat.pow_add, ih]
    ac_rfl

private theorem assignedZero (blocks : List Block) : assigned blocks (fun _ => 0) = 1 := by
  induction blocks with
  | nil => rfl
  | cons b bs ih => simpa [assigned] using ih

private theorem transposeProduct (blocks : List Block) (xs : List Nat)
    (E : Nat → Edge) (mark : Nat → Nat → Nat)
    (hs : ∀ i ∈ xs, (E i).a = assigned blocks (fun p => mark p i)) :
    prod Edge.a (xs.map E) = assigned blocks (fun p => (xs.map (mark p)).sum) := by
  induction xs with
  | nil => exact (assignedZero blocks).symm
  | cons i xs ih =>
    change (E i).a * prod Edge.a (xs.map E) =
      assigned blocks (fun p => mark p i + (xs.map (mark p)).sum)
    rw [assignedAdd, hs i (by simp), ih (fun j hj => hs j (by simp [hj]))]

private theorem assignedExt (blocks : List Block) (f g : Nat → Nat)
    (h : ∀ t ∈ blocks, f t.pattern = g t.pattern) : assigned blocks f = assigned blocks g := by
  induction blocks with
  | nil => rfl
  | cons t ts ih =>
    change t.factor ^ f t.pattern * assigned ts f = t.factor ^ g t.pattern * assigned ts g
    rw [h t (by simp), ih (fun s hs => h s (by simp [hs]))]

private theorem denominators (xs : List Nat) (E : Nat → Edge) (q : Nat)
    (h : ∀ i ∈ xs, (E i).den = q) : prod Edge.den (xs.map E) = q ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (E i).den * prod Edge.den (xs.map E) = q ^ (xs.length+1)
    rw [h i (by simp), ih (fun j hj => h j (by simp [hj])),Nat.pow_succ,Nat.mul_comm]

private theorem splitProd (es : List Edge) :
    prod Edge.den es = prod Edge.a es * prod Edge.b es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (e.a*e.b)*prod Edge.den es = (e.a*prod Edge.a es)*(e.b*prod Edge.b es)
    rw [ih]
    ac_rfl

private theorem factorsPositive (es : List Edge) : 0 < prod Edge.a es := by
  induction es with
  | nil => exact Nat.one_pos
  | cons e es ih => exact Nat.mul_pos e.aPos ih

/-- Algebraic bridge for arbitrary multiplicities. Once the total marks
of the two equal-length lists agree at every denominator block, a
coprimality test on each opposite edge numerator gives the gap divisors. -/
theorem localListDivisors (blocks : List Block)
    (disjoint : blocks.Pairwise (fun u v => u.factor.Coprime v.factor))
    (pos neg : List Nat) (len : pos.length = neg.length) (E : Nat → Edge) (mark : Nat → Nat → Nat)
    (counts : ∀ t ∈ blocks, (pos.map (mark t.pattern)).sum = (neg.map (mark t.pattern)).sum)
    (localSides : ∀ i ∈ pos++neg, LocalSides blocks (fun p => mark p i) (E i))
    {n d : Nat} (reduced : n.Coprime d)
    (ratio : prod Edge.plus (pos.map E) * d = prod Edge.plus (neg.map E) * n) :
    n ∣ prod Edge.gap (pos.map E) ∧ d ∣ prod Edge.gap (neg.map E) := by
  let P := pos.map E
  let N := neg.map E
  have hp (i) (h : i ∈ pos) := localSides i (List.mem_append_left _ h)
  have hn (i) (h : i ∈ neg) := localSides i (List.mem_append_right _ h)
  have aeq : prod Edge.a P = prod Edge.a N := by
    rw [transposeProduct blocks pos E mark (fun i hi => allocationFromLocal disjoint (hp i hi)),
      transposeProduct blocks neg E mark (fun i hi => allocationFromLocal disjoint (hn i hi))]
    exact assignedExt _ _ _ counts
  have deneq : prod Edge.den P = prod Edge.den N := by
    rw [denominators pos E _ (fun i hi => (hp i hi).product.symm),
      denominators neg E _ (fun i hi => (hn i hi).product.symm),len]
  have pair := deneq
  rw [splitProd P, splitProd N, aeq] at pair
  have beq := Nat.eq_of_mul_eq_mul_left (factorsPositive N) pair
  have balance : prod Edge.a P * prod Edge.b N = prod Edge.b P * prod Edge.a N := by
    rw [aeq,beq,Nat.mul_comm]
  have cross : (prod Edge.plus P * prod Edge.den N) * d =
      (prod Edge.den P * prod Edge.plus N) * n := by
    change prod Edge.plus P * d = prod Edge.plus N * n at ratio
    rw [deneq]
    calc
      _ = (prod Edge.plus P*d)*prod Edge.den N := by ac_rfl
      _ = _ := by rw [ratio]; ac_rfl
  exact balancedReducedDivides P N reduced balance cross

/-- At the nine-pattern boundary there is either a missing four-cycle
quadrant or a fixed, simple degree-three or degree-five relation for
which the reduced ratio can be enumerated from the column gaps.
The choice of same or opposite marks is explicit. -/
theorem ninePatternDivisorLaw {lo hi : Nat} (hl : lo < 256) (hh : hi < 256)
    (size : (support lo hi).length ≤ 9) (blocks : List Block)
    (disjoint : blocks.Pairwise (fun u v => u.factor.Coprime v.factor))
    (patterns : ∀ t ∈ blocks, t.pattern < 16 ∧ occupied lo hi t.pattern = true) :
    Missing lo hi ∨ ∃ r : Relation, r.valid = true ∧ ∃ sw < 16,
      ∀ (useOpposite : Bool) (E : Nat → Edge) (n d : Nat),
        (∀ i ∈ r.pos++r.neg, LocalSides blocks (fun p => blockMark useOpposite sw p i) (E i)) →
        n.Coprime d → prod Edge.plus (r.pos.map E)*d = prod Edge.plus (r.neg.map E)*n →
        n ∣ prod Edge.gap (r.pos.map E) ∧ d ∣ prod Edge.gap (r.neg.map E) := by
  rcases atMostNine hl hh size with missing | ⟨r,valid,sw,hsw,counts⟩
  · exact Or.inl missing
  · refine Or.inr ⟨r,valid,sw,hsw,?_⟩
    intro choice E n d hs co ratio
    have len : r.pos.length = r.neg.length := by
      simp only [Relation.valid,Bool.and_eq_true,beq_iff_eq] at valid
      grind
    apply localListDivisors blocks disjoint r.pos r.neg len E (blockMark choice sw) _ hs co ratio
    intro t ht
    have h := patterns t ht
    exact markBalance r.pos r.neg len sw t.pattern (counts t.pattern h.1 h.2) choice

end SquareAdditiveSearch.NinePatterns

#print axioms SquareAdditiveSearch.NinePatterns.markBalance
#print axioms SquareAdditiveSearch.NinePatterns.localListDivisors
#print axioms SquareAdditiveSearch.NinePatterns.ninePatternDivisorLaw
