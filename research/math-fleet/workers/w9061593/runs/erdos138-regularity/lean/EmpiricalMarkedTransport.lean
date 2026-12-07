import WeightedEndpointTransport

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

private theorem nonnegative_disagreement {H:Type*} [Fintype H] [DecidableEq H]
    (a b:H→ℝ) (ha:∀ u,0≤a u) (hb:∀ u,0≤b u) : 0≤disagreementWeight a b := by
  unfold disagreementWeight
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · simp
  · simpa using mul_nonneg (ha i) (hb j)

/-- A displacement-indexed comparison law controls the disagreement of
the original and translated pair marks for each physical shift separately.
All sums are unnormalized and allow empty fibers of the underlying marked row. -/
theorem all_displacements_marked_transport {G H:Type*} [Fintype G] [AddCommGroup G]
    [Fintype H] [DecidableEq H] (w:G→ℝ) (hw:∀ x,0≤w x)
    (P:G→G→H→ℝ) (np:∀ x y s,0≤P x y s) (prob:∀ x y,(∑ s,P x y s)=1)
    (R:G→H→ℝ) (nr:∀ t s,0≤R t s) (d:G) :
    (∑ x,∑ y,min (w x) (w (x+d))*min (w y) (w (y+d))*
      (disagreementWeight (P x y) (P (x+d) (y+d))*(∑ s,R (y-x) s)))≤
      2*(∑ x,∑ y,w x*w y*disagreementWeight (P x y) (R (y-x))) := by
  classical
  let F:=fun x y:G=>w x*w y*disagreementWeight (P x y) (R (y-x))
  have shift (a:G) : (∑ y,F a (y+d))=∑ y,F a y :=
    Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _=>rfl)
  have both:(∑ x,∑ y,F (x+d) (y+d))=∑ x,∑ y,F x y := by
    simp_rw [shift]
    exact Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _=>rfl)
  have one (x y:G) :
      min (w x) (w (x+d))*min (w y) (w (y+d))*
        (disagreementWeight (P x y) (P (x+d) (y+d))*(∑ s,R (y-x) s))≤
      F x y+F (x+d) (y+d) := by
    let Q:=P (x+d) (y+d)
    let U:=R (y-x)
    have cut:=disagreement_via_reference (P x y) Q U (np x y) (np _ _) (nr _)
    have p₀:(∑ s,P x y s)=1:=prob _ _
    have p₁:(∑ s,Q s)=1:=prob _ _
    rw [p₀,p₁,mul_one,one_mul] at cut
    have ends:=min_transport_both_ends (w x) (w (x+d)) (w y) (w (y+d))
      (hw _) (hw _) (hw _) (hw _)
    have pos:0≤min (w x) (w (x+d))*min (w y) (w (y+d)) :=
      mul_nonneg (le_min (hw _) (hw _)) (le_min (hw _) (hw _))
    have cut':=mul_le_mul_of_nonneg_left cut pos
    rw [mul_add] at cut'
    have old:=mul_le_mul_of_nonneg_right ends.1 (nonnegative_disagreement (P x y) U (np _ _) (nr _))
    have new:=mul_le_mul_of_nonneg_right ends.2 (nonnegative_disagreement Q U (np _ _) (nr _))
    have eq:(y+d)-(x+d)=y-x:=by abel
    simpa only [F,Q,U,eq] using cut'.trans (add_le_add old new)
  calc
    _ ≤ ∑ x,∑ y,(F x y+F (x+d) (y+d)) :=
      Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun y _=>one x y))
    _ = _ := by simp only [Finset.sum_add_distrib,both,F];ring


noncomputable def empiricalMarkedDifference {G H:Type*} [Fintype G] [AddCommGroup G]
    (w:G→ℝ) (P:G→G→H→ℝ) (t:G) (v:H) : ℝ :=
  ∑ x,w x*w (x+t)*P x (x+t) v

private theorem disagreement_left_sum {I H:Type*} [Fintype I] [Fintype H] [DecidableEq H]
    (w:I→ℝ) (f:I→H→ℝ) (R:H→ℝ) :
    disagreementWeight (fun v=>∑ i,w i*f i v) R=∑ i,w i*disagreementWeight (f i) R := by
  classical
  have add (u v:H→ℝ) : disagreementWeight (fun t=>u t+v t) R=
      disagreementWeight u R+disagreementWeight v R := by
    simp only [disagreementWeight,add_mul,Finset.sum_add_distrib]
  have scale (c:ℝ) (u:H→ℝ) : disagreementWeight (fun t=>c*u t) R=c*disagreementWeight u R := by
    simp only [disagreementWeight,Finset.mul_sum,mul_assoc]
  have part (S:Finset I) :
      disagreementWeight (fun v=>∑ i∈S,w i*f i v) R=∑ i∈S,w i*disagreementWeight (f i) R := by
    induction S using Finset.induction_on with
    | empty=>simp [disagreementWeight]
    | @insert a S ha ih=>
      simp only [Finset.sum_insert ha]
      rw [add,scale,ih]
  exact part univ

private theorem witness_defect_as_fiber_sum {G H:Type*} [Fintype G] [AddCommGroup G]
    [Fintype H] [DecidableEq H] (w:G→ℝ) (P:G→G→H→ℝ) (R:G→H→ℝ) :
    (∑ x,∑ y,w x*w y*disagreementWeight (P x y) (R (y-x)))=
      ∑ t,disagreementWeight (empiricalMarkedDifference w P t) (R t) := by
  classical
  have row (x:G) : (∑ t,w x*w (x+t)*disagreementWeight (P x (x+t)) (R t))=
      ∑ y,w x*w y*disagreementWeight (P x y) (R (y-x)) := by
    apply Fintype.sum_equiv (Equiv.addLeft x)
    intro t
    change _=w x*w (x+t)*disagreementWeight (P x (x+t)) (R (x+t-x))
    rw [show x+t-x=t by abel]
  calc
    _ = ∑ x,∑ t,w x*w (x+t)*disagreementWeight (P x (x+t)) (R t) :=
      Finset.sum_congr rfl (fun x _=>(row x).symm)
    _ = ∑ t,∑ x,w x*w (x+t)*disagreementWeight (P x (x+t)) (R t) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      exact (disagreement_left_sum (fun x=>w x*w (x+t)) (fun x=>P x (x+t)) (R t)).symm

/-- With the empirical difference witness, the entire right side is precisely
the marked failure count among equal physical differences. -/
theorem physical_transport_le_twice_empirical_defect {G H:Type*}
    [Fintype G] [AddCommGroup G] [Fintype H] [DecidableEq H] (w:G→ℝ) (hw:∀ x,0≤w x)
    (P:G→G→H→ℝ) (np:∀ x y s,0≤P x y s) (prob:∀ x y,(∑ s,P x y s)=1) (d:G) :
    (∑ x,∑ y,min (w x) (w (x+d))*min (w y) (w (y+d))*
      (disagreementWeight (P x y) (P (x+d) (y+d))*(∑ s,empiricalMarkedDifference w P (y-x) s)))≤
      2*∑ t,disagreementWeight (empiricalMarkedDifference w P t) (empiricalMarkedDifference w P t) := by
  have nr (t:G) (s:H):0≤empiricalMarkedDifference w P t s :=
    Finset.sum_nonneg (fun x _=>mul_nonneg (mul_nonneg (hw _) (hw _)) (np _ _ _))
  simpa only [witness_defect_as_fiber_sum] using
    all_displacements_marked_transport w hw P np prob (empiricalMarkedDifference w P) nr d

/-- In abelian output groups, comparing the two old-point differences is
the identical event to comparing the two displacements of individual marks. -/
theorem parallel_pair_marks_equivalent {H:Type*} [AddCommGroup H] (x y x' y':H) :
    y-x=y'-x' ↔ x'-x=y'-y := by
  constructor
  · intro h
    calc
      x'-x = (y-x)+x'-y := by abel
      _ = _ := by rw [h] <;> abel
  · intro h
    calc
      y-x = (x'-x)+y-x' := by abel
      _ = _ := by rw [h] <;> abel

end E138Regularity.Higher
