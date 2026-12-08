import NearPerfectCircle

noncomputable section
namespace Erdos132.NearPerfectGeometry
open Finset
open scoped Classical

/-- A nonempty finite real set can be preserved by reflections about only one center. -/
theorem reflected_constant_unique {B : Finset ℝ} (nonempty : B.Nonempty) {K L : ℝ}
    (left : ∀c∈B,K-c∈B) (right : ∀c∈B,L-c∈B) : K=L := by
  let low := B.min' nonempty
  let high := B.max' nonempty
  have lowmem : low∈B := min'_mem B nonempty
  have highmem : high∈B := max'_mem B nonempty
  have klow := B.min'_le _ (left high highmem)
  have khigh := B.le_max' _ (left low lowmem)
  have llow := B.min'_le _ (right high highmem)
  have lhigh := B.le_max' _ (right low lowmem)
  change low≤K-high at klow
  change K-low≤high at khigh
  change low≤L-high at llow
  change L-low≤high at lhigh
  linarith

/-- If 2m antipodal sites and their m actual short chord squares also account for
all the spokes at a diameter-free site, a noncentral observer lies on the same
circle. No cyclic or regular polygon assumption is used. -/
theorem antipodal_observer_radius (T : Finset Plane) (O x : Plane) (R : ℝ) (positive : 0<R)
    (circle : ∀p∈T,dist p O=R) (anti : ∀p∈T,O+O-p∈T)
    (B : Finset ℝ) (nonempty : B.Nonempty) (size : T.card=2*B.card)
    (short : ∀c∈B,0<c ∧ c<(2*R)^2)
    (realized : ∀c∈B,∃p∈T,∃q∈T,dist p q^2=c)
    (chords : ∀p∈T,∀q∈T,0<dist p q^2 → dist p q^2<(2*R)^2 → dist p q^2∈B)
    (ne : x≠O) (spokes : ∀p∈T,dist p x^2∈B) : dist x O=R := by
  classical
  have old (c : ℝ) (hc : c∈B) : (2*R)^2-c∈B := by
    obtain ⟨p,hp,q,hq,hit⟩ := realized c hc
    have eq := opposite_distance_sum p q O
    rw [hit,circle p hp,circle q hq] at eq
    have reflected : (2*R)^2-c=dist p (O+O-q)^2 := by nlinarith only [eq]
    rw [reflected]
    apply chords _ hp _ (anti q hq)
    · linarith only [reflected,(short c hc).2]
    · linarith only [reflected,(short c hc).1]
  have fibers := saturated_fibers T B (fun p=>dist p x^2) spokes size
    (fun c _=>circle_fiber_le_two T O x R c ne circle)
  let K := 2*(dist x O^2+R^2)
  have observer (c : ℝ) (hc : c∈B) : K-c∈B := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp
      (by rw [fibers c hc]; decide : 0<(T.filter (fun p=>dist p x^2=c)).card)
    obtain ⟨pt,hit⟩ := mem_filter.mp hp
    have eq := opposite_distance_sum x p O
    rw [dist_comm x p,hit,circle p pt,dist_comm x (O+O-p)] at eq
    have reflect : K-c=dist (O+O-p) x^2 := by dsimp [K]; linarith only [eq]
    rw [reflect]
    exact spokes _ (anti p pt)
  have eq := reflected_constant_unique nonempty observer old
  change 2*(dist x O^2+R^2)=(2*R)^2 at eq
  have sq : dist x O^2=R^2 := by nlinarith only [eq]
  simpa only [Real.sqrt_sq (dist_nonneg x O),Real.sqrt_sq positive.le] using congrArg Real.sqrt sq

/-- At a physical circle point, the point itself and its antipode take the
two exceptional values. Every other squared spoke value has capacity two. -/
theorem anchored_circle_capacity (Z : Finset Plane) (O p : Plane) (R : ℝ) (pos : 0<R)
    (pc : dist p O=R) (circle : ∀z∈Z,dist z O=R) (B : Finset ℝ)
    (allowed : ∀z∈Z,z≠p → z≠O+O-p → dist z p^2∈B) : Z.card≤2*B.card+2 := by
  classical
  let W := (Z.erase p).erase (O+O-p)
  have fromW {z : Plane} (hz : z∈W) : z∈Z ∧ z≠p ∧ z≠O+O-p := by
    obtain ⟨anti,old⟩ := mem_erase.mp hz
    obtain ⟨diff,member⟩ := mem_erase.mp old
    exact ⟨member,diff,anti⟩
  have ne : p≠O := dist_pos.mp (pc.symm ▸ pos)
  have cap := circle_palette_capacity W O p R B ne (fun z hz=>circle z (fromW hz).1)
    (fun z hz=>allowed z (fromW hz).1 (fromW hz).2.1 (fromW hz).2.2)
  have erase (A : Finset Plane) (y : Plane) : A.card≤(A.erase y).card+1 := by
    by_cases h : y∈A
    · rw [card_erase_of_mem h] <;> omega
    · rw [erase_eq_of_notMem h] <;> omega
  have first := erase Z p
  have second := erase (Z.erase p) (O+O-p)
  change ((Z.erase p).erase (O+O-p)).card≤2*B.card at cap
  omega

/-- The reflection about O exchanges the two distances in an antipodal pair. -/
theorem turn_spoke (O x p : Plane) : dist (O+O-x) p=dist x (O+O-p) := by
  rw [dist_eq_norm,dist_eq_norm]
  rw [show O+O-x-p= -(x-(O+O-p)) by abel,norm_neg]

theorem turn_radius (O x : Plane) : dist (O+O-x) O=dist x O := by
  simpa only [add_sub_cancel_right] using turn_spoke O x O

/-- Two distinct admissible circle completions of an antipodal 2m-site core
with only m short lengths must themselves be antipodal. -/
theorem two_circle_completions (T : Finset Plane) (O p x y : Plane) (R : ℝ) (pos : 0<R)
    (pT : p∈T) (circle : ∀z∈T,dist z O=R) (anti : ∀z∈T,O+O-z∈T)
    (B : Finset ℝ) (size : T.card=2*B.card)
    (short : ∀z∈T,z≠p → z≠O+O-p → dist z p^2∈B)
    (xT : x∉T) (yT : y∉T) (different : x≠y) (xc : dist x O=R) (yc : dist y O=R)
    (xs : ∀z∈T,dist z x^2∈B) (ys : ∀z∈T,dist z y^2∈B) : y=O+O-x := by
  classical
  by_contra missed
  let w := O+O-x
  have wc : dist w O=R := (turn_radius O x).trans xc
  have wT : w∉T := by
    intro hit
    have twice := anti w hit
    have identity : O+O-w=x := by dsimp [w]; abel
    exact xT (identity ▸ twice)
  have wx : w≠x := by
    intro eq
    have h := opposite_distance_sum x x O
    change O+O-x=x at eq
    rw [eq,dist_self,xc] at h
    nlinarith only [h,sq_pos_of_pos pos]
  have wy : w≠y := Ne.symm missed
  let Z := insert w (insert y (insert x T))
  have cardZ : Z.card=T.card+3 := by
    have hy : y∉insert x T := by simp [different.symm,yT]
    have hw : w∉insert y (insert x T) := by simp [wy,wx,wT]
    simp only [Z,card_insert_of_notMem hw,card_insert_of_notMem hy,card_insert_of_notMem xT]
  have inCircle (z : Plane) (hz : z∈Z) : dist z O=R := by
    simp only [Z,mem_insert] at hz
    rcases hz with rfl|rfl|rfl|h
    · exact wc
    · exact yc
    · exact xc
    · exact circle z h
  have spoke (z : Plane) (hz : z∈Z) (zp : z≠p) (za : z≠O+O-p) : dist z p^2∈B := by
    simp only [Z,mem_insert] at hz
    rcases hz with rfl|rfl|rfl|h
    · change dist (O+O-x) p^2∈B
      rw [turn_spoke,dist_comm x (O+O-p)]
      exact xs _ (anti p pT)
    · rw [dist_comm]; exact ys p pT
    · rw [dist_comm]; exact xs p pT
    · exact short z h zp za
  have bound := anchored_circle_capacity Z O p R pos (circle p pT) inCircle B spoke
  omega

end Erdos132.NearPerfectGeometry
#print axioms Erdos132.NearPerfectGeometry.reflected_constant_unique
#print axioms Erdos132.NearPerfectGeometry.antipodal_observer_radius
#print axioms Erdos132.NearPerfectGeometry.anchored_circle_capacity
#print axioms Erdos132.NearPerfectGeometry.two_circle_completions
