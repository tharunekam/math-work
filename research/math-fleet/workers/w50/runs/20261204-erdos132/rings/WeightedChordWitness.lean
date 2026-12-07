import WeightedChordRows

namespace Erdos132.WeightedChordWitness

open Finset
open Erdos132.RegularRingCross (Model)
open Erdos132.WeightedChordRows (internalRows crossRows aligned_rows_with_singleton)
open Erdos132.RegularChordOrder (sqChord)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

theorem scale_chord (n p k : ℕ) (c r s : ℝ) :
    sqChord n p (c*r) (c*s) k = c^2*sqChord n p r s k := by
  unfold sqChord
  ring

theorem scale_internal (n : ℕ) {c : ℝ} (hc : c ≠ 0) (r w : ℝ) :
    internalRows n (c*r) (c^2*w) = internalRows n r w := by
  unfold internalRows
  apply sum_congr rfl
  intro i _
  have test : sqChord n 0 (c*r) (c*r) (i.val+1)=c^2*w ↔ sqChord n 0 r r (i.val+1)=w := by
    rw [scale_chord]
    exact ⟨mul_left_cancel₀ (pow_ne_zero 2 hc),congrArg (fun x : ℝ => c^2*x)⟩
  by_cases eq : sqChord n 0 r r (i.val+1)=w
  · simp only [if_pos (test.mpr eq), if_pos eq]
  · have scaled := fun h => eq (test.mp h)
    simp only [if_neg scaled, if_neg eq]

theorem scale_cross (n m p : ℕ) {c : ℝ} (hc : c ≠ 0) (r s w : ℝ) :
    crossRows n m p (c*r) (c*s) (c^2*w) = crossRows n m p r s w := by
  unfold crossRows
  apply sum_congr rfl
  intro i _
  have test : sqChord n p (c*r) (c*s) i.val=c^2*w ↔ sqChord n p r s i.val=w := by
    rw [scale_chord]
    exact ⟨mul_left_cancel₀ (pow_ne_zero 2 hc),congrArg (fun x : ℝ => c^2*x)⟩
  by_cases eq : sqChord n p r s i.val=w
  · simp only [if_pos (test.mpr eq), if_pos eq]
  · have scaled := fun h => eq (test.mp h)
    simp only [if_neg scaled, if_neg eq]

noncomputable def total (n m p : ℕ) (r w : ℝ) : ℕ :=
  internalRows n r w + internalRows m 1 w + crossRows n m p r 1 w

theorem cross_swap (n m p : ℕ) (r s w : ℝ) :
    crossRows n m p r s w = crossRows n m p s r w := by
  unfold crossRows
  apply sum_congr rfl
  intro i _
  have eq : sqChord n p r s i.val = sqChord n p s r i.val := by unfold sqChord; ring
  rw [eq]

/-- In the outer-radius normalization the m-gon has relative radius q.
The same angular index and parity are used for the swapped cross factors. -/
noncomputable def inverseTotal (n m p : ℕ) (q w : ℝ) : ℕ :=
  internalRows n 1 w + internalRows m q w + crossRows n m p q 1 w

/-- A single parity works at *all* positive common scales, even when
different certificates choose different polygons for radius one. -/
theorem any_scale (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (divides : m ∣ n) (aligned : P.phase^(2*n)=1) :
    ∃ p : ℕ, p ≤ 1 ∧ ∀ c : ℝ, 0 < c → ∀ w : ℝ, 0<w →
      pairMultiplicity (P.outer n∪P.inner m) (c*Real.sqrt w) =
        internalRows n (‖P.outerScale‖/c) w + internalRows m (‖P.base‖/c) w +
        crossRows n m p (‖P.outerScale‖/c) (‖P.base‖/c) w := by
  obtain ⟨p,hp,counts⟩ := aligned_rows_with_singleton P n m hn divides aligned
  refine ⟨p,hp,?_⟩
  intro c hc w hw
  have h := counts (c*Real.sqrt w) (mul_pos hc (Real.sqrt_pos.mpr hw))
  have undo (z : ℝ) : c*(z/c)=z := by field_simp [hc.ne'] <;> ring
  have out : internalRows n ‖P.outerScale‖ (c^2*w) = internalRows n (‖P.outerScale‖/c) w := by
    simpa only [undo] using scale_internal n hc.ne' (‖P.outerScale‖/c) w
  have inn : internalRows m ‖P.base‖ (c^2*w) = internalRows m (‖P.base‖/c) w := by
    simpa only [undo] using scale_internal m hc.ne' (‖P.base‖/c) w
  have across : crossRows n m p ‖P.outerScale‖ ‖P.base‖ (c^2*w) =
      crossRows n m p (‖P.outerScale‖/c) (‖P.base‖/c) w := by
    simpa only [undo] using scale_cross n m p hc.ne' (‖P.outerScale‖/c) (‖P.base‖/c) w
  rw [mul_pow,Real.sq_sqrt hw.le,out,inn,across] at h
  exact h

theorem normalized_both (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (divides : m ∣ n) (aligned : P.phase^(2*n)=1) :
    ∃ p : ℕ, p ≤ 1 ∧ ∀ w : ℝ, 0<w →
        pairMultiplicity (P.outer n∪P.inner m) (‖P.base‖*Real.sqrt w) = total n m p P.ratio w ∧
        pairMultiplicity (P.outer n∪P.inner m) (‖P.outerScale‖*Real.sqrt w) =
          inverseTotal n m p P.ratio⁻¹ w := by
  obtain ⟨p,hp,all⟩ := any_scale P n m hn divides aligned
  refine ⟨p,hp,?_⟩
  intro w hw
  have cp := norm_pos_iff.mpr P.base_ne
  have op := norm_pos_iff.mpr P.outer_ne
  have radii : ‖P.outerScale‖ / ‖P.base‖ = P.ratio := by
    rw [Erdos132.PhysicalChordSpectra.outer_radius]
    field_simp [cp.ne'] <;> ring
  have inverse : ‖P.base‖ / ‖P.outerScale‖ = P.ratio⁻¹ := by
    rw [Erdos132.PhysicalChordSpectra.outer_radius]
    field_simp [cp.ne',P.ratio_pos.ne'] <;> ring
  constructor
  · simpa only [radii,div_self cp.ne',total] using all ‖P.base‖ cp w hw
  · have h := all ‖P.outerScale‖ op w hw
    rw [div_self op.ne',inverse,cross_swap n m p 1 P.ratio⁻¹ w] at h
    exact h

theorem normalized (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (divides : m ∣ n) (aligned : P.phase^(2*n)=1) :
    ∃ p : ℕ, p ≤ 1 ∧ ∀ w : ℝ, 0<w →
      pairMultiplicity (P.outer n ∪ P.inner m) (‖P.base‖*Real.sqrt w) = total n m p P.ratio w := by
  obtain ⟨p,hp,both⟩ := normalized_both P n m hn divides aligned
  exact ⟨p,hp,fun w hw => (both w hw).1⟩

/-- A positive multiplicity certifies that the length is realized. -/
theorem rare_from_count (S : Finset Erdos132.CircleIncidence.Plane) (d : ℝ)
    (atleast : 1 ≤ pairMultiplicity S d) (atmost : pairMultiplicity S d ≤ S.card) :
    d ∈ rareDistances S := by
  classical
  have enough := atleast
  change 1 ≤ (S.offDiag.filter (fun p => dist p.1 p.2=d)).card/2 at enough
  have pos : 0 < (S.offDiag.filter (fun p => dist p.1 p.2=d)).card := by omega
  obtain ⟨e,he⟩ := card_pos.mp pos
  obtain ⟨off,val⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_image.mpr ⟨e,off,val⟩,atleast,atmost⟩

def Witnesses (K N : ℕ) (frequency : ℝ → ℕ) : Prop :=
  ∃ W : Finset ℝ, K ≤ W.card ∧ ∀ w ∈ W, 0<w ∧ 1 ≤ frequency w ∧ frequency w ≤ N

theorem project (S : Finset Erdos132.CircleIncidence.Plane) (K N : ℕ) (size : S.card = N)
    (c : ℝ) (positive : 0 < c) (frequency : ℝ → ℕ)
    (counts : ∀ w : ℝ, 0<w → pairMultiplicity S (c*Real.sqrt w) = frequency w)
    (witnesses : Witnesses K N frequency) : K ≤ (rareDistances S).card := by
  classical
  obtain ⟨W,large,valid⟩ := witnesses
  apply large.trans
  apply card_le_card_of_injOn (fun w : ℝ => c*Real.sqrt w)
  · intro w hw
    obtain ⟨pos,lower,upper⟩ := valid w hw
    apply rare_from_count
    · rw [counts w pos]
      exact lower
    · rw [counts w pos,size]
      exact upper
  · intro x hx y hy equal
    have sq := congrArg (fun z : ℝ => z^2) (mul_left_cancel₀ positive.ne' equal)
    simpa only [Real.sq_sqrt (valid x hx).1.le,Real.sq_sqrt (valid y hy).1.le] using sq

private theorem configuration_card (P : Model) (n m : ℕ) [NeZero n] [NeZero m] :
    (P.outer n ∪ P.inner m).card = n+m := by
  rw [card_union_of_disjoint (P.disjoint n m)]
  exact congrArg₂ Nat.add
    (Erdos132.RegularRingCoordinates.polygon_card n P.center P.outerScale P.outer_ne)
    (Erdos132.RegularRingCoordinates.polygon_card m P.center P.base P.base_ne)

/-- Certificates may choose the unit polygon separately for each first
collision and parity. The actual scale used in the projection is determined
by that choice. -/
theorem certificate_either (P : Model) (n m K : ℕ) [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (divides : m ∣ n) (aligned : P.phase^(2*n)=1)
    (rows : ∀ p : ℕ, p≤1 →
      Witnesses K (n+m) (total n m p P.ratio) ∨ Witnesses K (n+m) (inverseTotal n m p P.ratio⁻¹)) :
    K ≤ (rareDistances (P.outer n∪P.inner m)).card := by
  obtain ⟨p,hp,both⟩ := normalized_both P n m hn divides aligned
  rcases rows p hp with forward|inverse
  · exact project _ K (n+m) (configuration_card P n m) _ (norm_pos_iff.mpr P.base_ne)
      _ (fun w hw => (both w hw).1) forward
  · exact project _ K (n+m) (configuration_card P n m) _ (norm_pos_iff.mpr P.outer_ne)
      _ (fun w hw => (both w hw).2) inverse

theorem certificate (P : Model) (n m K : ℕ) [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (divides : m ∣ n) (aligned : P.phase^(2*n)=1)
    (rows : ∀ p : ℕ, p≤1 → ∃ W : Finset ℝ, K ≤ W.card ∧
      ∀ w ∈ W, 0<w ∧ 1 ≤ total n m p P.ratio w ∧ total n m p P.ratio w ≤ n+m) :
    K ≤ (rareDistances (P.outer n∪P.inner m)).card :=
  certificate_either P n m K hn divides aligned (fun p hp => Or.inl (rows p hp))

/-- Two different normalized squared values suffice in each parity. -/
theorem two_witnesses (P : Model) (n m : ℕ) [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (divides : m ∣ n) (aligned : P.phase^(2*n)=1)
    (rows : ∀ p : ℕ, p≤1 → ∃ u v : ℝ, u ≠ v ∧
      (0 < u ∧ 1 ≤ total n m p P.ratio u ∧ total n m p P.ratio u ≤ n+m) ∧
      (0 < v ∧ 1 ≤ total n m p P.ratio v ∧ total n m p P.ratio v ≤ n+m)) :
    2 ≤ (rareDistances (P.outer n∪P.inner m)).card := by
  classical
  apply certificate P n m 2 hn divides aligned
  intro p hp
  obtain ⟨u,v,ne,first,second⟩ := rows p hp
  refine ⟨{u,v},by simp [ne],?_⟩
  intro w hw
  rcases mem_insert.mp hw with equal|last
  · simpa only [equal] using first
  · simpa only [mem_singleton.mp last] using second

end Erdos132.WeightedChordWitness
#print axioms Erdos132.WeightedChordWitness.scale_chord
#print axioms Erdos132.WeightedChordWitness.scale_internal
#print axioms Erdos132.WeightedChordWitness.scale_cross
#print axioms Erdos132.WeightedChordWitness.normalized
#print axioms Erdos132.WeightedChordWitness.rare_from_count
#print axioms Erdos132.WeightedChordWitness.certificate
#print axioms Erdos132.WeightedChordWitness.two_witnesses
#print axioms Erdos132.WeightedChordWitness.cross_swap
#print axioms Erdos132.WeightedChordWitness.any_scale
#print axioms Erdos132.WeightedChordWitness.normalized_both
#print axioms Erdos132.WeightedChordWitness.project
#print axioms Erdos132.WeightedChordWitness.certificate_either
