import TorsionRowsPhysical

namespace Erdos132.WeightedAxialRows

open OddGridAxis OddGridSpectrum OddOrbitPure PhysicalOddSpokes
open TorsionRowsPhysical
open scoped ComplexConjugate Classical

def axial (q : ℕ) (p : ℂ) : Prop := ∃ h : ℂ, h^q=1 ∧ p=h*conj p

theorem coincident {q : ℕ} (pos : 0<q) {p x y : ℂ} (hx : x∈grid q)
    (hy : y∈grid q) (different : x≠y) (hit : sqd p x=sqd p y) : axial q p := by
  have xe := (mem_grid pos).mp hx
  have ye := (mem_grid pos).mp hy
  have ux := unit_of_root pos.ne' xe
  have uy := unit_of_root pos.ne' ye
  have xn := nonzero_of_unit ux
  have yn := nonzero_of_unit uy
  change (((dist p x)^2 : ℝ):ℂ)=(((dist p y)^2 : ℝ):ℂ) at hit
  rw [squared p x ux,squared p y uy] at hit
  change p*conj p+1-(conj p*x+p/x)=p*conj p+1-(conj p*y+p/y) at hit
  have eq : (x-y)*(p-x*y*conj p)=0 := by
    field_simp [xn,yn] at hit
    linear_combination hit
  exact ⟨x*y,by rw [mul_pow,xe,ye,one_mul],
    sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr different))⟩

theorem injective_on {q : ℕ} (pos : 0<q) {p : ℂ} (apart : ¬ axial q p) :
    Set.InjOn (sqd p) (↑(grid q) : Set ℂ) := by
  intro x hx y hy hit
  by_contra different
  exact apart (coincident pos hx hy different hit)

theorem fiber_one {q : ℕ} (pos : 0<q) {p : ℂ} (apart : ¬ axial q p)
    {B : Finset ℂ} (marked : B⊆grid q) (d : ℂ) :
    (B.filter fun x => sqd p x=d).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨xb,ex⟩ := Finset.mem_filter.mp hx
  obtain ⟨yb,ey⟩ := Finset.mem_filter.mp hy
  exact injective_on pos apart (marked xb) (marked yb) (ex.trans ey.symm)

theorem unit_disjoint {q : ℕ} (pos : 0<q) {p v : ℂ} (up : ‖p‖=1) (uv : ‖v‖=1)
    (separate : ¬ related q p v) {B : Finset ℂ} (marked : B⊆grid q) :
    Disjoint (B.image (sqd p)) (B.image (sqd v)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro d dp dv
  obtain ⟨x,xb,ex⟩ := Finset.mem_image.mp dp
  obtain ⟨y,yb,ey⟩ := Finset.mem_image.mp dv
  have xq := (mem_grid pos).mp (marked xb)
  have yq := (mem_grid pos).mp (marked yb)
  have sq := ex.trans ey.symm
  have hit := (UnitShellRarity.true_square (d:=dist v y) dist_nonneg).mp sq
  exact separate (DihedralSpokes.same_radius (unit_of_root pos.ne' xq)
    (unit_of_root pos.ne' yq) xq yq (uv.trans up.symm) hit.symm)

#print axioms coincident
#print axioms injective_on
#print axioms fiber_one
#print axioms unit_disjoint

end Erdos132.WeightedAxialRows