import PencilPinnedObstruction

namespace PinnedPencils.Linear
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

private theorem coord_square (u v : Plane) :
    dist u v ^ 2=(u 0-v 0)^2+(u 1-v 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]

/-- An artificial second centre can be placed sufficiently far along a strict
inward supporting direction to satisfy both lens inequalities. -/
theorem supporting_lens (A : Finset Plane) (o : Plane) (ho : o∈A)
    (wx wy : ℝ) (axis : 0<wx^2+wy^2)
    (support : ∀z∈A,z≠o→0<wx*(z 0-o 0)+wy*(z 1-o 1)) :
    ∃b : Plane,(∀z∈A,dist b z≤dist o b) ∧ (∀z∈A,dist o z≤dist b o) := by
  classical
  let q := wx^2+wy^2
  let proj (z : Plane) := wx*(z 0-o 0)+wy*(z 1-o 1)
  let f (z : Plane) := max (dist o z^2/q) (dist o z^2/(2*proj z))
  let t : ℝ := max 1 (A.sup' ⟨o,ho⟩ f)
  let b : Plane := !₂[o 0+t*wx,o 1+t*wy]
  have b0 : b 0=o 0+t*wx := rfl
  have b1 : b 1=o 1+t*wy := rfl
  have gt : (1:ℝ)≤t := le_max_left _ _
  have tp : 0<t := lt_of_lt_of_le zero_lt_one gt
  have low (z : Plane) (hz:z∈A) : f z≤t := (le_sup' f hz).trans (le_max_right _ _)
  have ob : dist o b^2=t^2*q := by
    rw [coord_square,b0,b1]
    dsimp only [q]
    ring
  refine ⟨b,?_,?_⟩
  · intro z hz
    by_cases zo : z=o
    · subst z
      exact le_of_eq (dist_comm b o)
    · have pp : 0<2*proj z := mul_pos (by norm_num) (support z hz zo)
      have bound : dist o z^2≤t*(2*proj z) :=
        (div_le_iff₀ pp).mp ((le_max_right _ _).trans (low z hz))
      have expansion : dist b z^2=dist o b^2+dist o z^2-2*t*proj z := by
        rw [coord_square b z,coord_square o b,coord_square o z,b0,b1]
        dsimp only [proj]
        ring
      exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [bound,expansion])
  · intro z hz
    have bound : dist o z^2≤t*q := (div_le_iff₀ axis).mp ((le_max_left _ _).trans (low z hz))
    have cf : t≤t^2 := by nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr gt)]
    have full := bound.trans (mul_le_mul_of_nonneg_right cf axis.le)
    rw [←ob] at full
    simpa only [dist_comm b o] using (sq_le_sq₀ dist_nonneg dist_nonneg).mp full

private theorem strict_coordinates (A : Finset Plane) (o : Plane) (size : 3≤A.card)
    (exposed : IsExposed ℝ (A : Set Plane) {o}) :
    o∈A ∧ ∃wx wy : ℝ, 0<wx^2+wy^2 ∧ ∀z∈A,z≠o→0<wx*(z 0-o 0)+wy*(z 1-o 1) := by
  classical
  obtain ⟨l,identity⟩ := exposed (Set.singleton_nonempty o)
  have maximize (z : Plane) : z=o ↔ z∈A ∧ ∀y∈A,l y≤l z := by
    simpa only [Set.mem_singleton_iff,Set.mem_setOf_eq,Finset.mem_coe] using Set.ext_iff.mp identity z
  have atO := (maximize o).mp rfl
  let ex : Plane := !₂[1,0]
  let ey : Plane := !₂[0,1]
  have decomp (z : Plane) : z=(z 0) • ex + (z 1) • ey := by
    ext i
    fin_cases i
    · change z 0 = z 0*(1:ℝ)+z 1*0
      ring
    · change z 1 = z 0*(0:ℝ)+z 1*1
      ring
  have eval (z : Plane) : l z=z 0*l ex+z 1*l ey := by
    calc
      l z=l ((z 0) • ex+(z 1) • ey) := congrArg l (decomp z)
      _ = _ := by simp only [map_add,map_smul,smul_eq_mul]
  have inside (z : Plane) (hz:z∈A) (ne:z≠o) : 0<(-l ex)*(z 0-o 0)+(-l ey)*(z 1-o 1) := by
    have lt : l z<l o := lt_of_le_of_ne (atO.2 z hz) (fun same=>ne ((maximize z).mpr
      ⟨hz,fun y hy=>(atO.2 y hy).trans_eq same.symm⟩))
    rw [eval z,eval o] at lt
    linarith only [lt]
  have other : (A.erase o).Nonempty := card_pos.mp (by rw [card_erase_of_mem atO.1]; omega)
  obtain ⟨z,hz⟩ := other
  have pos := inside z (mem_erase.mp hz).2 (mem_erase.mp hz).1
  refine ⟨atO.1,-l ex,-l ey,?_,inside⟩
  by_cases X : -l ex=0
  · have Y : -l ey≠0 := fun h => by simpa only [X,h,zero_mul,add_zero,lt_self_iff_false] using pos
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero Y)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero X) (sq_nonneg _)

/-- Every exposed site of the actual finite configuration pins linearly many
globally frequent lengths whenever its rare-distance count stays bounded. -/
theorem exposed_pins_frequent (A : Finset Plane) (o : Plane) (size : 3≤A.card)
    (exposed : IsExposed ℝ (A : Set Plane) {o}) :
    A.card≤1+12*(4*((rareDistances A).card+2)+1)*
      ((rareDistances A).card+(pinnedFrequent A o).card+1)*((rareDistances A).card+3) := by
  classical
  obtain ⟨ho,wx,wy,axis,normal⟩ := strict_coordinates A o size exposed
  obtain ⟨b,left,right⟩ := supporting_lens A o ho wx wy axis normal
  let T := insert 0 (rareDistances A ∪ pinnedFrequent A o)
  have cover (z : Plane) (hz:z∈A) : dist o z∈T ∨ dist b z∈T := by
    apply Or.inl
    by_cases oz : o=z
    · subst z
      simp [T]
    · apply mem_insert_of_mem
      by_cases freq : A.card<pairMultiplicity A (dist o z)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ hz,freq⟩)
      · have present := length_mem ho hz oz
        exact mem_union_left _ (mem_filter.mpr
          ⟨present,OMA.R_erdos_132_R3_H2_R1.positive_mult present,le_of_not_gt freq⟩)
  have cap : T.card≤(rareDistances A).card+(pinnedFrequent A o).card+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
  exact (three_rank_budget size left right cover).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)) 1)

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.supporting_lens
#print axioms PinnedPencils.Linear.exposed_pins_frequent
