import lemmas.ProjectiveMask00To3F
import lemmas.ProjectiveMask40To7F
import lemmas.ProjectiveMask80ToBF
import lemmas.ProjectiveMaskC0ToFF

namespace SquareAdditiveSearch.ProjectiveMasks

private theorem tables (j : Nat) (hj : j < 16) : checked j = true := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst j; exact batch0
  · subst j; exact batch1
  · subst j; exact batch2
  · subst j; exact batch3
  · subst j; exact batch4
  · subst j; exact batch5
  · subst j; exact batch6
  · subst j; exact batch7
  · subst j; exact batch8
  · subst j; exact batch9
  · subst j; exact batch10
  · subst j; exact batch11
  · subst j; exact batch12
  · subst j; exact batch13
  · subst j; exact batch14
  · subst j; exact batch15

private theorem contents (x : Nat) (bound : x < 256) :
    ((List.range 9).all (fun w => overweight[w]!.testBit x ==
      decide (8 < (byteSupport x).length + w))) = true ∧
    ((List.range 8).all (fun p => blank[p]!.testBit x == !x.testBit p)) = true ∧
    coverage x = full := by
  have h := tables (x/16) (by omega)
  simp only [checked, Bool.and_eq_true] at h
  have i : x%16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have a := List.all_eq_true.mp h.1.1 (x%16) i
  have b := List.all_eq_true.mp h.1.2 (x%16) i
  have c := List.all_eq_true.mp h.2 (x%16) i
  have eq : x / 16 * 16 + x % 16 = x := by omega
  rw [eq] at a b c
  exact ⟨a,b,beq_iff_eq.mp c⟩

private theorem orWitness (xs : List Cell) (z hi lo : Nat)
    (yes : (xs.foldr (fun c acc => maskFor hi c ||| acc) z).testBit lo = true) :
    z.testBit lo = true ∨ ∃ c ∈ xs, (maskFor hi c).testBit lo = true := by
  induction xs with
  | nil => exact Or.inl yes
  | cons e xs ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at yes
    rcases yes with head | tail
    · exact Or.inr ⟨e, by simp, head⟩
    · rcases ih tail with base | ⟨c,hc,h⟩
      · exact Or.inl base
      · exact Or.inr ⟨c, by simp [hc], h⟩

private theorem andForall (xs : List Nat) (hi lo : Nat)
    (yes : (xs.foldr (fun p acc => absent hi p &&& acc) full).testBit lo = true) :
    ∀ p ∈ xs, (absent hi p).testBit lo = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Nat.testBit_and, Bool.and_eq_true] at yes
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact yes.1
    · exact ih yes.2 p hp

private theorem absentSound {hi lo p : Nat} (hl : lo < 256)
    (ok : (absent hi p).testBit lo = true) : occupied lo hi p = false := by
  by_cases hp : p < 8
  · have tab := List.all_eq_true.mp (contents lo hl).2.1 p (List.mem_range.mpr hp)
    have eq := beq_iff_eq.mp tab
    simp only [absent, if_pos hp] at ok
    simp [occupied, hp, ok] at eq ⊢
    simpa using eq
  · simp only [absent, if_neg hp] at ok
    cases h : hi.testBit (p-8) with
    | false => simp [occupied, hp, h]
    | true => simp [h] at ok

/-- Every at-most-eight-pattern support omits a quadrant on two disjoint
edges of the five vertices. The inputs are the low and high bytes of a
16-pattern projective support, where vertex 4 has sign zero. -/
theorem missingQuadrant {lo hi : Nat} (hl : lo < 256) (hh : hi < 256)
    (small : (support lo hi).length ≤ 8) :
    ∃ e : Matching, e.valid = true ∧ ∃ j < 4,
      ∀ p < 16, occupied lo hi p = true → projection e p ≠ j := by
  have cov := (contents hi hh).2.2
  have hit : (coverage hi).testBit lo = true := by
    rw [cov, full, Nat.testBit_two_pow_sub_one]
    simp [hl]
  rcases orWitness cells _ hi lo hit with weight | ⟨c,hc,good⟩
  · have wle : (byteSupport hi).length ≤ 8 := by
      simpa [byteSupport] using List.length_filter_le (fun p => hi.testBit p) (List.range 8)
    have tab := List.all_eq_true.mp (contents lo hl).1 (byteSupport hi).length
      (List.mem_range.mpr (by omega))
    rw [weight] at tab
    simp [support] at small
    simp at tab
    omega
  · have geom := List.all_eq_true.mp geometry c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at geom
    refine ⟨c.edges,geom.1.1,c.quadrant,geom.1.2,?_⟩
    intro p hp occ eq
    have g := List.all_eq_true.mp geom.2 p (List.mem_range.mpr hp)
    have member : p ∈ c.points := by simpa [eq] using g
    have notOcc := absentSound hl (andForall c.points hi lo good p member)
    simp [occ] at notOcc

/-- The threshold is sharp: 0x0777 has nine patterns and meets every
quadrant on each of the fifteen disjoint matchings listed above. -/
theorem ninePatternExample :
    (support 119 7).length = 9 ∧
    matchings.all (fun e => (List.range 4).all (fun j =>
      (List.range 16).any (fun p => occupied 119 7 p && projection e p == j))) = true := by
  decide +kernel


/-- A one counts an assigned denominator block in the plus factor. -/
def sameSide (a b : Bool) : Nat := (a == b).toNat

/-- Reversing one endpoint on each disjoint edge puts the missing quadrant
at the pair of simultaneous disagreements. The same reversals work for
every pattern outside that quadrant. -/
theorem switchQuadrant (a d b c : Bool) {j : Nat} (hj : j < 4)
    (away : (a != d).toNat + 2*(b != c).toNat ≠ j) :
    let D := d != !j.testBit 0
    let C := c != !j.testBit 1
    sameSide a b + sameSide C D = sameSide a C + sameSide b D := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    cases a <;> cases d <;> cases b <;> cases c <;> simp_all [sameSide, Nat.testBit_eq_decide_div_mod_eq]

/-- Fixed vertex switches give one four-cycle balance at every occupied
pattern, including supports with fewer than eight elements. -/
theorem uniformFourCycle {lo hi : Nat} (hl : lo < 256) (hh : hi < 256)
    (small : (support lo hi).length ≤ 8) :
    ∃ e : Matching, e.valid = true ∧ ∃ flipD flipC : Bool,
      ∀ p < 16, occupied lo hi p = true →
        let a := p.testBit e.a
        let d := p.testBit e.b != flipD
        let b := p.testBit e.c
        let c := p.testBit e.d != flipC
        sameSide a b + sameSide c d = sameSide a c + sameSide b d := by
  obtain ⟨e,valid,j,hj,miss⟩ := missingQuadrant hl hh small
  refine ⟨e,valid,!j.testBit 0,!j.testBit 1,?_⟩
  intro p hp occ
  exact switchQuadrant _ _ _ _ hj (miss p hp occ)

end SquareAdditiveSearch.ProjectiveMasks

#print axioms SquareAdditiveSearch.ProjectiveMasks.missingQuadrant
#print axioms SquareAdditiveSearch.ProjectiveMasks.ninePatternExample

#print axioms SquareAdditiveSearch.ProjectiveMasks.uniformFourCycle
