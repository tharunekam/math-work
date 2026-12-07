import QuadraticPaletteConclusion
import Mathlib.Data.Fintype.EquivFin

namespace Erdos132.QuadraticPaletteFinset
open Erdos132.PlanarGram Erdos132.QuadraticPalettePlane Erdos132.QuadraticPaletteField
open Erdos132.QuadraticPaletteSites Erdos132.SixQuadraticPalette

private theorem not_in_field {K : Subfield ℝ} {x : ℝ} (free : Independent K x) : x∉K := by
  intro inside
  let z : K := ⟨x,inside⟩
  have rule := linear free 1 (-z) (by simp [z])
  exact one_ne_zero (by simpa using rule.1 : (1:ℝ)=0)

/-- Membership formulation for an ordinary finite set of Euclidean sites.
Every scaled squared distance lies either in K or in x·K; one positive
distance of each type is witnessed. No colouring or graph data are required. -/
theorem quadratic (A : Finset Plane) (K : Subfield ℝ) (x k : ℝ)
    (positive : 0<x) (scale : 0<k) (size : 6≤A.card)
    (covered : ∀ a∈A, ∀ b∈A, a≠b → lengthSq k a b∈K ∨ lengthSq k a b/x∈K)
    (fixed : ∃ a∈A, ∃ b∈A, a≠b ∧ lengthSq k a b∈K)
    (varying : ∃ a∈A, ∃ b∈A, a≠b ∧ lengthSq k a b/x∈K) : Quadratic K x := by
  classical
  apply quadratic_of_not_independent
  intro free
  let S := {p // p∈A}
  let L (i j : S) := lengthSq k i.val j.val
  have symmetry (i j : S) : L i j=L j i := by
    simp only [L,lengthSq,sqDist,dist_comm i.val j.val]
  have lpos {i j : S} (ne : i≠j) : 0<L i j :=
    mul_pos scale (sqDist_pos (fun h => ne (Subtype.ext h)))
  have in_ratio (i j : S) (outside : L i j∉K) : L i j/x∈K := by
    by_cases same : i=j
    · subst j
      exfalso
      apply outside
      simpa [L,lengthSq,sqDist] using K.zero_mem
    · exact (covered i.val i.property j.val j.property
        (fun eq => same (Subtype.ext eq))).resolve_left outside
  let lab (i j : S) : Bool := if L i j∈K then false else true
  let w (i j : S) : K := if h : L i j∈K then ⟨L i j,h⟩ else ⟨L i j/x,in_ratio i j h⟩
  let M : Model S K x := {
    site := Subtype.val
    injective := Subtype.val_injective
    unit := k
    unit_pos := scale
    colour := lab
    symmetry := fun i j => by simp only [lab,symmetry i j]
    weight := w
    weight_pos := fun {i j} ne => by
      by_cases known : L i j∈K
      · simpa [w,known] using lpos ne
      · simpa [w,known] using div_pos (lpos ne) positive
    realized := fun i j => by
      change L i j=if lab i j then x*(w i j:ℝ) else (w i j:ℝ)
      by_cases known : L i j∈K
      · simp [lab,w,known]
      · simp [lab,w,known,positive.ne'] }
  have both : ∀ r : Bool, ∃ u v : S, u≠v ∧ M.colour u v≠r := by
    intro r
    cases r with
    | false =>
      obtain ⟨a,ha,b,hb,ne,inside⟩ := varying
      let i : S := ⟨a,ha⟩
      let j : S := ⟨b,hb⟩
      have neq : i≠j := fun eq => ne (congrArg Subtype.val eq)
      have ratio : L i j/x ∈K := inside
      have outside : L i j∉K := by
        intro h
        apply not_in_field free
        have inK := K.div_mem h ratio
        have nonzero : L i j≠0 := (lpos neq).ne'
        have eq : L i j/(L i j/x)=x := by field_simp [nonzero,positive.ne']
        rwa [eq] at inK
      exact ⟨i,j,neq,by simp [M,lab,outside]⟩
    | true =>
      obtain ⟨a,ha,b,hb,ne,inside⟩ := fixed
      let i : S := ⟨a,ha⟩
      let j : S := ⟨b,hb⟩
      have known : L i j∈K := inside
      exact ⟨i,j,fun h => ne (congrArg Subtype.val h),by simp [M,lab,known]⟩
  let eqv := Fintype.equivFin S
  have card : 6≤Fintype.card S := by simpa [S] using size
  let six (i : Fin 6) : S := eqv.symm (Fin.castLE card i)
  have inj : Function.Injective six := by
    intro i j same
    have step := eqv.symm.injective same
    exact Fin.ext (congrArg Fin.val step)
  obtain ⟨a,b,c,nz,row⟩ := Erdos132.QuadraticPaletteConclusion.quadratic M positive both six inj
  obtain ⟨az,bz,cz⟩ := free a b c row
  rcases nz with na|nb|nc
  · exact na az
  · exact nb bz
  · exact nc cz

end Erdos132.QuadraticPaletteFinset

#print axioms Erdos132.QuadraticPaletteFinset.quadratic
