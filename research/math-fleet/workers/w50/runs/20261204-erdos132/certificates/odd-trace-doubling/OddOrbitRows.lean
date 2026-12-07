import OddOrbitPure

namespace Erdos132.OddOrbitRows

open Polynomial OddGridAxis PhysicalOddSpokes OddGridSpectrum OddSignedOrbit OddOrbitPure
open scoped Polynomial Classical

/-- Intersecting a circle centered at a nonzero observer with the unit
circle gives a quadratic equation in the unit-circle coordinate. -/
theorem two_neighbors {q : ℕ} (pos : 0<q) {z : ℂ} (nz : z≠0) (d : ℂ) :
    ((grid q).filter (fun x => sqd z x=d)).card≤2 := by
  classical
  let w := (starRingEnd ℂ) z
  let p : ℂ[X] := C w*X^2+C (d-z*w-1)*X+C z
  have pn : p≠0 := by
    intro eq
    have zero := congrArg (fun f : ℂ[X] => f.eval 0) eq
    exact nz (by simpa [p] using zero)
  have roots : ((grid q).filter (fun x => sqd z x=d)).val⊆p.roots := by
    intro x hx
    obtain ⟨xG,eq⟩ := Finset.mem_filter.mp hx
    have unit := unit_of_root pos.ne' ((mem_grid pos).mp xG)
    have xn := nonzero_of_unit unit
    change (((dist z x)^2 : ℝ):ℂ)=d at eq
    rw [squared z x unit] at eq
    have scaled := congrArg (fun v : ℂ => v*x) eq
    change (z*w+1-(w*x+z/x))*x=d*x at scaled
    have simplify : (z*w+1-(w*x+z/x))*x=(z*w+1)*x-(w*x^2+z) := by
      field_simp [xn] <;> ring
    rw [simplify] at scaled
    apply (Polynomial.mem_roots pn).mpr
    change p.eval x=0
    simp only [p,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    linear_combination -scaled
  have degree : p.natDegree≤2 := by dsimp [p];compute_degree
  exact (Polynomial.card_le_degree_of_subset_roots roots).trans degree

theorem besides_grid {q : ℕ} (pos : 0<q) {b : ℝ} {r : ℂ} (root : r∈grid q)
    (ex : r*(b:ℂ)∉grid q) {u : ℂ} (ring : u∈ringSites q b) : u∉grid q := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ring
  intro h
  have sp := (mem_grid pos).mp hs
  have bp := (mem_grid pos).mp h
  rw [mul_pow,sp,one_mul] at bp
  apply ex
  exact (mem_grid pos).mpr (by rw [mul_pow,(mem_grid pos).mp root,bp,one_mul])

theorem outsider_rows {q : ℕ} (pos : 0<q) (b : ℝ) {A : Finset ℂ}
    (cover : A⊆insert 0 (grid q∪ringSites q b)) {d : ℂ} (pd : d∈pure q b)
    {z : ℂ} (nz : z≠0) (out : z∉grid q) (zA : z∈A) :
    ((A.erase z).filter (fun y => sqd z y=d)).card≤2 := by
  classical
  have sub : (A.erase z).filter (fun y => sqd z y=d)⊆(grid q).filter (fun y => sqd z y=d) := by
    intro y hy
    obtain ⟨hy,eq⟩ := Finset.mem_filter.mp hy
    obtain ⟨ne,ya⟩ := Finset.mem_erase.mp hy
    rcases cross_only pos b cover pd zA ya ne.symm eq with l|r
    · exact Finset.mem_filter.mpr ⟨l.2,eq⟩
    · exact False.elim (out r.2)
  exact (Finset.card_le_card sub).trans (two_neighbors pos nz d)

theorem outsider_size {q : ℕ} (pos : 0<q) {ζ : ℂ} (hz : IsPrimitiveRoot ζ q)
    {A : Finset ℂ} (sub : grid q⊆A) (center : (0:ℂ)∈A) (b : ℝ)
    (cover : A⊆insert 0 (grid q∪ringSites q b)) :
    2*(A\insert 0 (grid q)).card≤A.card := by
  classical
  let G := grid q
  let U := A\insert 0 G
  have eq : U⊆ringSites q b := by
    intro x hx
    obtain ⟨xa,away⟩ := Finset.mem_sdiff.mp hx
    have ne : x≠0 := fun h => away (Finset.mem_insert.mpr (Or.inl h))
    have out : x∉G := fun h => away (Finset.mem_insert_of_mem h)
    exact (Finset.mem_union.mp ((Finset.mem_insert.mp (cover xa)).resolve_left ne)).resolve_left out
  have count : U.card≤G.card := (Finset.card_le_card eq).trans Finset.card_image_le
  have base : G⊆A\U := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨sub hx,fun u => (Finset.mem_sdiff.mp u).2 (Finset.mem_insert_of_mem hx)⟩
  have bd := Finset.card_le_card base
  have us : U⊆A := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have total := Finset.card_sdiff_of_subset us
  change 2*U.card≤A.card
  have uc := Finset.card_le_card us
  omega

#print axioms two_neighbors
#print axioms besides_grid
#print axioms outsider_rows
#print axioms outsider_size

end Erdos132.OddOrbitRows
