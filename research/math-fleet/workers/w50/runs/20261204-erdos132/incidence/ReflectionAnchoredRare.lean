import ReflectionPartitionRare

namespace Erdos132.ReflectionAnchoredRare
open Finset OMA.S_erdos_132 Erdos132.PlanarGram
open Erdos132.ReflectionStarRare (flip)
open scoped Classical

private theorem ext2 {p q : Plane} (hx : p 0=q 0) (hy : p 1=q 1) : p=q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy

theorem same_or_flip {u v x y : Plane} (hu : u 1=0) (hv : v 1=0) (uv : u 0≠v 0)
    (a : sqDist u y=sqDist u x) (b : sqDist v y=sqDist v x) : y=x ∨ y=flip x := by
  simp only [sqDist_coords,hu,hv] at a b
  have prod : (2*(u 0-v 0))*(y 0-x 0)=0 := by linear_combination b-a
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr uv)))
  rw [hx] at a
  have ys : (y 1-x 1)*(y 1+x 1)=0 := by linear_combination a
  rcases mul_eq_zero.mp ys with yh|yh
  · exact Or.inl (ext2 hx (sub_eq_zero.mp yh))
  · right
    apply ext2 hx
    change y 1=-(x 1)
    linarith only [yh]

private theorem flip_axis {x : Plane} (h : x 1=0) : flip x=x := by
  apply ext2 rfl
  change -(x 1)=x 1
  simp [h]

private theorem both_flip (x y : Plane) : sqDist (flip x) (flip y)=sqDist x y := by
  rw [sqDist_coords,sqDist_coords]
  change (x 0-y 0)^2+(-x 1-(-y 1))^2=(x 0-y 0)^2+(x 1-y 1)^2
  ring

private theorem right_flip (x y : Plane) : sqDist x (flip y)-sqDist x y=4*x 1*y 1 := by
  rw [sqDist_coords,sqDist_coords]
  change (x 0-y 0)^2+(x 1-(-y 1))^2-((x 0-y 0)^2+(x 1-y 1)^2)=_
  ring

theorem horizontal (A : Finset Plane) :
    Collinear ℝ ((↑(A.filter (fun p => p 1=0)) : Set Plane)) := by
  classical
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨(0:Plane),(!₂[1,0]:Plane),?_⟩
  intro p hp
  have hy : p 1=0 := (Finset.mem_filter.mp hp).2
  refine ⟨p 0,?_⟩
  apply ext2
  · simp
  · simpa using hy

/-- Normalize two frozen anchors on the horizontal axis. Equality of their two
spokes forces every site either to stay or to flip. A uniform nontrivial
rescaling of exactly the marked squared lengths then gives the canonical
linear lower bound, regardless of the number of marks or sites. -/
theorem quarter (A : Finset Plane) (f : Plane→Plane) (M : Finset ℝ)
    (u v : Plane) (h : ℝ) (hn : 2≤A.card) (hu : u 1=0) (hv : v 1=0) (uv : u 0≠v 0)
    (a : ∀ x∈A, sqDist u (f x)=sqDist u x) (b : ∀ x∈A, sqDist v (f x)=sqDist v x)
    (hp : 0<h) (h1 : h≠1) (nonempty : M.Nonempty)
    (realized : ∀ d∈M, ∃e∈A.offDiag, dist e.1 e.2=d)
    (measured : ∀ e∈A.offDiag, sqDist (f e.1) (f e.2)=
      if dist e.1 e.2∈M then h*sqDist e.1 e.2 else sqDist e.1 e.2) :
    A.card≤4*(rareDistances A).card+2 := by
  classical
  let B := A.filter (fun x => x 1=0)
  let P := A.filter (fun x => x 1≠0 ∧ f x=x)
  let Q := A.filter (fun x => f x≠x)
  have state (x : Plane) (hx : x∈A) (moved : f x≠x) : f x=flip x :=
    (same_or_flip hu hv uv (a x hx) (b x hx)).resolve_left moved
  have qhigh (x : Plane) (hx : x∈Q) : x 1≠0 := by
    obtain ⟨xa,nx⟩ := mem_filter.mp hx
    intro hzero
    exact nx ((state x xa nx).trans (flip_axis hzero))
  have dis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z zp zq
    exact (mem_filter.mp zq).2 (mem_filter.mp zp).2.2
  have changed (x y : Plane) (he : (x,y)∈A.offDiag) :
      dist x y∈M ↔ sqDist (f x) (f y)≠sqDist x y := by
    have data := measured (x,y) he
    change sqDist (f x) (f y)=(if dist x y∈M then h*sqDist x y else sqDist x y) at data
    by_cases hm : dist x y∈M
    · rw [if_pos hm] at data
      refine ⟨fun _ eq => ?_,fun _ => hm⟩
      have nz := (sqDist_pos (mem_offDiag.mp he).2.2).ne'
      have bad : (h-1)*sqDist x y=0 := by linear_combination eq-data
      exact h1 (sub_eq_zero.mp ((mul_eq_zero.mp bad).resolve_right nz))
    · rw [if_neg hm] at data
      exact ⟨fun m => (hm m).elim,fun ne => (ne data).elim⟩
  have forward (x y : Plane) (hx : x∈A) (hy : y∈A) (fixed : f x=x) (moved : f y≠y)
      (ne : sqDist (f x) (f y)≠sqDist x y) : x∈P ∧ y∈Q := by
    have xl : x 1≠0 := by
      intro zero
      apply ne
      rw [fixed,state y hy moved]
      have delta := right_flip x y
      rw [zero] at delta
      linarith only [delta]
    exact ⟨mem_filter.mpr ⟨hx,xl,fixed⟩,mem_filter.mpr ⟨hy,moved⟩⟩
  have cover (e : Plane × Plane) (he : e∈A.offDiag) (hm : dist e.1 e.2∈M) :
      (e.1∈P ∧ e.2∈Q) ∨ (e.2∈P ∧ e.1∈Q) := by
    rcases e with ⟨x,y⟩
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp he
    have ne := (changed x y he).mp hm
    by_cases fx : f x=x <;> by_cases fy : f y=y
    · exact (ne (by rw [fx,fy])).elim
    · exact Or.inl (forward x y hx hy fx fy ne)
    · have rev : sqDist (f y) (f x)≠sqDist y x := by
        simpa only [sqDist,dist_comm (f y) (f x),dist_comm y x] using ne
      exact Or.inr (forward y x hy hx fy fx rev)
    · exact (ne (by rw [state x hx fx,state y hy fy,both_flip])).elim
  have reps (d : ℝ) (hd : d∈M) : ∃x∈P, ∃y∈Q, dist x y=d := by
    obtain ⟨e,he,eq⟩ := realized d hd
    rcases cover e he (eq.symm ▸ hd) with h|h
    · exact ⟨e.1,h.1,e.2,h.2,eq⟩
    · exact ⟨e.2,h.1,e.1,h.2,(dist_comm _ _).trans eq⟩
  have cross_data (x : Plane) (xp : x∈P) (y : Plane) (yq : y∈Q) :
      dist x y∈M ∧ (h-1)*sqDist x y=4*x 1*y 1 := by
    obtain ⟨hx,xhi,fx⟩ := mem_filter.mp xp
    obtain ⟨hy,fy⟩ := mem_filter.mp yq
    have xy : x≠y := fun he => Finset.disjoint_left.mp dis xp (he.symm ▸ yq)
    have edge := (mem_offDiag.mpr ⟨hx,hy,xy⟩ : (x,y)∈A.offDiag)
    have delta := right_flip x y
    have ne : sqDist (f x) (f y)≠sqDist x y := by
      rw [fx,state y hy fy]
      intro same
      have bad : 4*x 1*y 1=0 := by linear_combination same-delta
      exact (mul_ne_zero (mul_ne_zero (by norm_num) xhi) (qhigh y yq)) bad
    have hm := (changed x y edge).mpr ne
    have actual := measured (x,y) edge
    change sqDist (f x) (f y)=(if dist x y∈M then h*sqDist x y else sqDist x y) at actual
    rw [if_pos hm,fx,state y hy fy] at actual
    exact ⟨hm,by linear_combination delta-actual⟩
  obtain ⟨d,hd⟩ := nonempty
  obtain ⟨x,xp,y,yq,_⟩ := reps d hd
  apply ReflectionPartitionRare.quarter (B:=B) (P:=P) (Q:=Q) (M:=M) (k:=h-1) hn
    (Finset.filter_subset _ _) (horizontal A) (sub_ne_zero.mpr h1) (by linarith)
  refine ⟨filter_subset _ _,filter_subset _ _,?_,?_,?_,qhigh,dis,?_,⟨x,xp⟩,⟨y,yq⟩,
    fun z hz t ht => (cross_data z hz t ht).2,
    fun z hz t ht => (cross_data z hz t ht).1,reps,cover⟩
  · intro z hz hb
    exact (mem_filter.mp hz).2.1 (mem_filter.mp hb).2
  · intro z hz hb
    exact qhigh z hz (mem_filter.mp hb).2
  · intro z hz
    exact (mem_filter.mp hz).2.1
  · intro z hz
    obtain ⟨za,zb⟩ := mem_sdiff.mp hz
    have high : z 1≠0 := fun eq => zb (mem_filter.mpr ⟨za,eq⟩)
    by_cases fz : f z=z
    · exact mem_union_left _ (mem_filter.mpr ⟨za,high,fz⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨za,fz⟩)

end Erdos132.ReflectionAnchoredRare
#print axioms Erdos132.ReflectionAnchoredRare.same_or_flip
#print axioms Erdos132.ReflectionAnchoredRare.horizontal
#print axioms Erdos132.ReflectionAnchoredRare.quarter
