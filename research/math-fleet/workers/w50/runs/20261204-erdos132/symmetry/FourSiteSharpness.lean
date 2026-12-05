import OMAStatements.S_erdos_132

namespace Erdos132.FourSiteSharpness

open Finset OMA.S_erdos_132
open scoped Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma spectrum_of_five_edges (a b c d : Plane) (L : ℝ) (different : (2 : ℝ) ≠ L)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (dab : dist a b = 2) (dbc : dist b c = 2) (dcd : dist c d = 2)
    (dad : dist a d = 2) (dbd : dist b d = 2) (dac : dist a c = L) :
    let A : Finset Plane := {a,b,c,d}
    A.card = 4 ∧ pairMultiplicity A 2 = 5 ∧ pairMultiplicity A L = 1 ∧ rareDistances A = {L} := by
  classical
  dsimp only
  let A : Finset Plane := {a,b,c,d}
  change A.card = 4 ∧ pairMultiplicity A 2 = 5 ∧ pairMultiplicity A L = 1 ∧ rareDistances A = {L}
  let E : Finset (Plane × Plane) := {(a,c),(c,a)}
  have size : A.card = 4 := by simp [A,ab,ac,ad,bc,bd,cd]
  have eqs : E.card = 2 := by simp [E,ac]
  have ordinary (x y : Plane) (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
      dist x y = 2 ∨ (x,y) ∈ E := by
    simp only [A,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | exact (hne rfl).elim
      | left; assumption
      | left; rw [dist_comm]; assumption
      | exact Or.inr (mem_insert_self _ _)
      | exact Or.inr (mem_insert_of_mem (mem_singleton_self _))
  have exceptional (p : Plane × Plane) (hp : p ∈ E) :
      p ∈ A.offDiag ∧ dist p.1 p.2 = L := by
    simp only [E,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨mem_offDiag.mpr ⟨by simp [A],by simp [A],ac⟩,dac⟩
    · exact ⟨mem_offDiag.mpr ⟨by simp [A],by simp [A],ac.symm⟩,(dist_comm _ _).trans dac⟩
  have sub : E ⊆ A.offDiag := by
    intro p hp
    exact (exceptional p hp).1
  have shortEdges : A.offDiag.filter (fun p => dist p.1 p.2 = 2) = A.offDiag \ E := by
    ext p
    constructor
    · intro h
      obtain ⟨edge,short⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨edge,fun he => different (short.symm.trans (exceptional p he).2)⟩
    · intro h
      obtain ⟨edge,omitted⟩ := mem_sdiff.mp h
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp edge
      exact mem_filter.mpr ⟨edge,(ordinary p.1 p.2 hx hy hxy).resolve_right omitted⟩
  have longEdges : A.offDiag.filter (fun p => dist p.1 p.2 = L) = E := by
    ext p
    constructor
    · intro h
      obtain ⟨edge,long⟩ := mem_filter.mp h
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp edge
      exact (ordinary p.1 p.2 hx hy hxy).resolve_left (fun short => different (short.symm.trans long))
    · exact fun he => mem_filter.mpr (exceptional p he)
  have nshort : pairMultiplicity A 2 = 5 := by
    change (A.offDiag.filter (fun p => dist p.1 p.2 = 2)).card / 2 = 5
    rw [shortEdges,card_sdiff_of_subset sub,offDiag_card,size,eqs]
  have nlong : pairMultiplicity A L = 1 := by
    change (A.offDiag.filter (fun p => dist p.1 p.2 = L)).card / 2 = 1
    rw [longEdges,eqs]
  refine ⟨size,nshort,nlong,?_⟩
  ext r
  constructor
  · intro hr
    obtain ⟨image,_,most⟩ := mem_filter.mp hr
    obtain ⟨p,edge,rfl⟩ := mem_image.mp image
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp edge
    rcases ordinary p.1 p.2 hx hy hxy with short | long
    · rw [short,nshort,size] at most
      omega
    · exact mem_singleton.mpr (exceptional p long).2
  · intro hr
    obtain rfl := mem_singleton.mp hr
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(a,c),?_,dac⟩,by omega,by omega⟩
    exact mem_offDiag.mpr ⟨by simp [A],by simp [A],ac⟩

-- The coordinates below are those of the four-site witness in W118,
-- previously used in leandromusser's Erdős 94 false-step review #195367.
noncomputable def sites : Finset Plane :=
  {(!₂[0,0] : Plane), (!₂[2,0] : Plane), (!₂[3,Real.sqrt 3] : Plane), (!₂[1,Real.sqrt 3] : Plane)}

noncomputable def center : Plane := !₂[3/2,Real.sqrt 3/2]

private lemma coordinate_ne {a b c d : ℝ} (h : a ≠ c) :
    (!₂[a,b] : Plane) ≠ !₂[c,d] := by
  intro eq
  apply h
  simpa using congrArg (fun p : Plane => p 0) eq

private lemma side_length (a b c d : ℝ) (h : (a-c)^2 + (b-d)^2 = 4) :
    dist (!₂[a,b] : Plane) !₂[c,d] = 2 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  change Real.sqrt ((a-c)^2+(b-d)^2) = 2
  rw [h]
  norm_num

/-- At four sites the threshold fails. The rhombus has five pairs of length
two and one pair of length twice the square root of three. -/
theorem exact_profile : sites.card = 4 ∧ pairMultiplicity sites 2 = 5 ∧
    pairMultiplicity sites (2*Real.sqrt 3) = 1 ∧ rareDistances sites = {2*Real.sqrt 3} := by
  apply spectrum_of_five_edges (!₂[0,0]) (!₂[2,0]) (!₂[3,Real.sqrt 3]) (!₂[1,Real.sqrt 3]) (2*Real.sqrt 3)
  · intro h
    have root : Real.sqrt 3 = 1 := by linarith
    have squared := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [root] at squared
    norm_num at squared
  all_goals first | exact coordinate_ne (by norm_num) | skip
  all_goals first | apply side_length; norm_num | skip
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  change Real.sqrt ((0-3)^2+(0-Real.sqrt 3)^2) = 2*Real.sqrt 3
  have e : ((0:ℝ)-3)^2+(0-Real.sqrt 3)^2 = 4*3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [e,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

/-- Reflection through the diagonal midpoint interchanges opposite sites. -/
theorem reflection : ∀ x ∈ sites, center+center-x ∈ sites := by
  have swap (a b c d : ℝ) (x : 3/2+3/2-a = c) (y : Real.sqrt 3/2+Real.sqrt 3/2-b = d) :
      center+center-(!₂[a,b] : Plane) = !₂[c,d] := by
    ext i
    fin_cases i
    · exact x
    · exact y
  intro x hx
  simp only [sites,mem_insert,mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl (swap _ _ _ _ (by ring) (by ring))))
  · exact Or.inr (Or.inr (Or.inr (swap _ _ _ _ (by ring) (by ring))))
  · exact Or.inl (swap _ _ _ _ (by ring) (by ring))
  · exact Or.inr (Or.inl (swap _ _ _ _ (by ring) (by ring)))

private lemma extreme (A : Finset Plane) (v : Plane) (f : Plane →ₗ[ℝ] ℝ)
    (exposed : ∀ z ∈ A, z ≠ v → f z < f v) :
    v ∉ convexHull ℝ (↑(A.erase v) : Set Plane) := by
  intro within
  have bound : convexHull ℝ (↑(A.erase v) : Set Plane) ⊆ {z | f z < f v} := by
    refine convexHull_min ?_ (convex_halfSpace_lt f.isLinear _)
    intro z hz
    obtain ⟨ne,inside⟩ := mem_erase.mp hz
    exact exposed z inside ne
  exact (lt_irrefl (f v)) (bound within)

/-- Each of the four points is exposed by a linear functional, so the
whole example is already in convex position. -/
theorem convex_position : ∀ v ∈ sites, v ∉ convexHull ℝ (↑(sites.erase v) : Set Plane) := by
  let X : Plane →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
  let Y : Plane →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
  let F : Plane →ₗ[ℝ] ℝ := (2 : ℝ) • X - Real.sqrt 3 • Y
  have px (a b : ℝ) : X (!₂[a,b] : Plane) = a := rfl
  have skew (a b : ℝ) : F (!₂[a,b] : Plane) = 2*a - Real.sqrt 3*b := rfl
  intro v hv
  simp only [sites,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · apply extreme sites _ (-X)
    intro z hz ne
    simp only [sites,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact (ne rfl).elim | norm_num [px]
  · apply extreme sites _ F
    intro z hz ne
    simp only [sites,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first
      | exact (ne rfl).elim
      | simp only [skew]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · apply extreme sites _ X
    intro z hz ne
    simp only [sites,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact (ne rfl).elim | norm_num [px]
  · apply extreme sites _ (-F)
    intro z hz ne
    simp only [sites,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first
      | exact (ne rfl).elim
      | simp only [LinearMap.neg_apply,skew]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end Erdos132.FourSiteSharpness

#print axioms Erdos132.FourSiteSharpness.exact_profile
#print axioms Erdos132.FourSiteSharpness.reflection
#print axioms Erdos132.FourSiteSharpness.convex_position
