import lemmas.AssignedFourCycle

namespace SquareAdditiveSearch.ProjectiveMasks

open SquareAdditiveSearch.Multiplicative

/-- A projective mark selects the plus numerator if it is one and the
minus numerator if zero. A whole denominator block must be coprime to the
opposite edge numerator. The factors are read directly from the denominator. -/
structure LocalSides (blocks : List Block) (mark : Nat → Nat) (e : Edge) : Prop where
  product : (blocks.map Block.factor).prod = e.den
  side : ∀ t ∈ blocks,
    (mark t.pattern = 1 ∧ t.factor.Coprime e.minus) ∨
    (mark t.pattern = 0 ∧ t.factor.Coprime e.plus)

private theorem inProduct (blocks : List Block) (t : Block) (ht : t ∈ blocks) :
    t.factor ∣ (blocks.map Block.factor).prod := by
  induction blocks with
  | nil => simp at ht
  | cons b bs ih =>
    change t.factor ∣ b.factor * (bs.map Block.factor).prod
    rcases List.mem_cons.mp ht with rfl | mem
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih mem) (Nat.dvd_mul_left _ _)

private theorem coprimeAssigned {a : Nat} (blocks : List Block) (mark : Nat → Nat)
    (co : ∀ t ∈ blocks, a.Coprime t.factor) : a.Coprime (assigned blocks mark) := by
  induction blocks with
  | nil => exact Nat.coprime_one_right _
  | cons t ts ih =>
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(co t (by simp)).pow_right _, ih (fun s hs => co s (by simp [hs]))⟩

private theorem assignedDvd (blocks : List Block) (mark : Nat → Nat) (z : Nat)
    (disjoint : blocks.Pairwise (fun u v => u.factor.Coprime v.factor))
    (piece : ∀ t ∈ blocks, mark t.pattern = 0 ∨ (mark t.pattern = 1 ∧ t.factor ∣ z)) :
    assigned blocks mark ∣ z := by
  induction blocks with
  | nil => exact Nat.one_dvd z
  | cons t ts ih =>
    obtain ⟨co,tail⟩ := List.pairwise_cons.mp disjoint
    have rest := ih tail (fun s hs => piece s (by simp [hs]))
    change t.factor ^ mark t.pattern * assigned ts mark ∣ z
    rcases piece t (by simp) with hz | ⟨ho,div⟩
    · simpa [hz] using rest
    · rw [ho,Nat.pow_one]
      exact (coprimeAssigned ts mark co).mul_dvd_of_dvd_of_dvd div rest

private theorem combineAssignments (blocks : List Block) (mark : Nat → Nat)
    (bit : ∀ t ∈ blocks, mark t.pattern = 0 ∨ mark t.pattern = 1) :
    assigned blocks mark * assigned blocks (fun p => 1-mark p) = (blocks.map Block.factor).prod := by
  induction blocks with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun s hs => bit s (by simp [hs]))
    change (t.factor ^ mark t.pattern * assigned ts mark) *
      (t.factor ^ (1-mark t.pattern) * assigned ts (fun p => 1-mark p)) =
      t.factor * (ts.map Block.factor).prod
    calc
      _ = (t.factor ^ mark t.pattern * t.factor ^ (1-mark t.pattern)) *
          (assigned ts mark * assigned ts (fun p => 1-mark p)) := by ac_rfl
      _ = _ := by rcases bit t (by simp) with h | h <;> simp [h,tail]

/-- The assigned block product equals the actual edge factor. Pairwise
coprime blocks can be composite and no valuation calculus is needed. -/
theorem allocationFromLocal {blocks : List Block} {mark : Nat → Nat} {e : Edge}
    (disjoint : blocks.Pairwise (fun u v => u.factor.Coprime v.factor))
    (sides : LocalSides blocks mark e) : e.a = assigned blocks mark := by
  have plusDiv : e.a ∣ e.plus := ⟨e.a*e.g, by unfold Edge.plus; rw [Nat.pow_two]; ac_rfl⟩
  have minusDiv : e.b ∣ e.minus := ⟨e.b*e.h, by unfold Edge.minus; rw [Nat.pow_two]; ac_rfl⟩
  have localDiv (t : Block) (ht : t ∈ blocks) :
      (mark t.pattern=1 ∧ t.factor ∣ e.a) ∨ (mark t.pattern=0 ∧ t.factor ∣ e.b) := by
    have total := inProduct blocks t ht
    rw [sides.product] at total
    rcases sides.side t ht with ⟨one,co⟩ | ⟨zero,co⟩
    · exact Or.inl ⟨one,(Nat.Coprime.coprime_dvd_right minusDiv co).dvd_of_dvd_mul_right total⟩
    · exact Or.inr ⟨zero,(Nat.Coprime.coprime_dvd_right plusDiv co).dvd_of_dvd_mul_left total⟩
  have first := assignedDvd blocks mark e.a disjoint (fun t ht => by
    rcases localDiv t ht with yes | ⟨no,_⟩
    · exact Or.inr yes
    · exact Or.inl no)
  have second := assignedDvd blocks (fun p => 1-mark p) e.b disjoint (fun t ht => by
    rcases localDiv t ht with ⟨one,_⟩ | ⟨zero,div⟩
    · exact Or.inl (by simp [one])
    · exact Or.inr ⟨by simp [zero],div⟩)
  have whole := (combineAssignments blocks mark (fun t ht => by
    rcases localDiv t ht with ⟨one,_⟩ | ⟨zero,_⟩
    · exact Or.inr one
    · exact Or.inl zero)).trans sides.product
  let A := assigned blocks mark
  let B := assigned blocks (fun p => 1-mark p)
  change A*B = e.a*e.b at whole
  obtain ⟨l,al⟩ := first
  obtain ⟨r,br⟩ := second
  change e.a = A*l at al
  change e.b = B*r at br
  have pos : 0 < A*B := whole ▸ Nat.mul_pos e.aPos e.bPos
  have cross : (A*B)*(l*r) = (A*B)*1 := by
    calc
      _ = (A*l)*(B*r) := by ac_rfl
      _ = A*B := by rw [← al,← br,whole]
      _ = _ := by simp
  have lr := Nat.eq_of_mul_eq_mul_left pos cross
  simpa [Nat.eq_one_of_mul_eq_one_right lr] using al

/-- The support-eight ratio divisor test from a factorization of the common
denominator and the coprimality of every block with the opposite raw edge
factor. The four assignment products need not be supplied. -/
theorem localSupportEightDivisorLaw {lo hi : Nat} (hl : lo < 256) (hh : hi < 256)
    (small : (support lo hi).length ≤ 8) (blocks : List Block)
    (disjoint : blocks.Pairwise (fun u v => u.factor.Coprime v.factor))
    (validBlocks : ∀ t ∈ blocks, t.pattern < 16 ∧ occupied lo hi t.pattern = true) :
    ∃ e : Matching, e.valid = true ∧ ∃ flipD flipC : Bool,
      let f := scores e flipD flipC
      ∀ (ab cd ac bd : Edge) (n d : Nat),
        LocalSides blocks (fun p => (f p).ab) ab →
        LocalSides blocks (fun p => (f p).cd) cd →
        LocalSides blocks (fun p => (f p).ac) ac →
        LocalSides blocks (fun p => (f p).bd) bd →
        n.Coprime d → ab.plus * cd.plus * d = ac.plus * bd.plus * n →
        n ∣ ab.gap * cd.gap ∧ d ∣ ac.gap * bd.gap := by
  obtain ⟨e,valid,fd,fc,law⟩ := supportEightDivisorLaw hl hh small blocks validBlocks
  refine ⟨e,valid,fd,fc,?_⟩
  intro f ab cd ac bd n d hab hcd hac hbd co ratio
  apply law ab cd ac bd n d _ (allocationFromLocal disjoint hab) (allocationFromLocal disjoint hcd)
    (allocationFromLocal disjoint hac) (allocationFromLocal disjoint hbd) co ratio
  rw [←hab.product,←hcd.product,←hac.product,←hbd.product]

end SquareAdditiveSearch.ProjectiveMasks

#print axioms SquareAdditiveSearch.ProjectiveMasks.allocationFromLocal
#print axioms SquareAdditiveSearch.ProjectiveMasks.localSupportEightDivisorLaw
