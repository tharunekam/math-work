import OddDiameterPhysical
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos132.OddDiameterMoments
open Finset
open Erdos132.CircleIncidence (Plane)
open PinnedIncidences (deg neighbors)

noncomputable def lengths (B : Finset Plane) : Finset ℝ := B.offDiag.image (fun p => dist p.1 p.2)
noncomputable def moment (B : Finset Plane) (x : Plane) : ℝ := ∑ y∈B,(dist x y)^2
noncomputable def center (B : Finset Plane) : Plane :=
  WithLp.toLp 2 (fun i => (∑ y∈B,y i)/(B.card:ℝ))

private theorem moment_expand (B : Finset Plane) (x : Plane) :
    moment B x=(B.card:ℝ)*(x 0^2+x 1^2)-2*x 0*(∑ y∈B,y 0)-
      2*x 1*(∑ y∈B,y 1)+(∑ y∈B,y 0^2+y 1^2) := by
  calc
    moment B x = ∑ y∈B, (x 0^2+x 1^2-2*x 0*y 0-2*x 1*y 1+(y 0^2+y 1^2)) := by
      apply sum_congr rfl
      intro y _
      rw [Erdos132.DiameterArc.dist_sq_coords]
      ring
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      ring

theorem equal_radius (B : Finset Plane) (positive : 0<B.card) (x y : Plane)
    (same : moment B x=moment B y) : dist (center B) x=dist (center B) y := by
  have n : (B.card:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt positive
  have h : (B.card:ℝ)*((dist (center B) x)^2-(dist (center B) y)^2)=moment B x-moment B y := by
    rw [Erdos132.DiameterArc.dist_sq_coords,Erdos132.DiameterArc.dist_sq_coords,moment_expand,moment_expand]
    change (B.card:ℝ)*((((∑ z∈B,z 0)/(B.card:ℝ)-x 0)^2+((∑ z∈B,z 1)/(B.card:ℝ)-x 1)^2)
      -(((∑ z∈B,z 0)/(B.card:ℝ)-y 0)^2+((∑ z∈B,z 1)/(B.card:ℝ)-y 1)^2))=_
    field_simp [n] <;> ring
  rw [same,sub_self] at h
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left n)
  simpa only [Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt eq

theorem moment_rows (B : Finset Plane) {x : Plane} (hx : x∈B) :
    moment B x=∑ d∈lengths B, (deg B x d:ℝ)*d^2 := by
  classical
  have contains {y : Plane} (hy : y∈B.erase x) : dist x y∈lengths B :=
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,(mem_erase.mp hy).2,(mem_erase.mp hy).1.symm⟩,rfl⟩
  calc
    moment B x = ∑ y∈B.erase x,(dist x y)^2 := by
      simpa [moment] using (sum_erase_add B (fun y => (dist x y)^2) hx).symm
    _ = ∑ y∈B.erase x, ∑ d∈lengths B, (if dist x y=d then d^2 else 0) := by
      apply sum_congr rfl
      intro y hy
      rw [sum_eq_single (dist x y)]
      · simp
      · intro d _ ne; simp [Ne.symm ne]
      · intro no; exact (no (contains hy)).elim
    _ = ∑ d∈lengths B, ∑ y∈B.erase x, (if dist x y=d then d^2 else 0) := sum_comm
    _ = ∑ d∈lengths B, (deg B x d:ℝ)*d^2 := by
      apply sum_congr rfl
      intro d _
      rw [←sum_filter]
      simp [deg,neighbors,nsmul_eq_mul]

theorem every_row_two {m : Nat} {B : Finset Plane} (size : B.card=2*m+1)
    (few : (lengths B).card≤m) (cap : ∀x∈B,∀d : ℝ,deg B x d≤2) :
    ∀ x∈B,∀d∈lengths B,deg B x d=2 := by
  classical
  intro x hx d hd
  have row := PinnedIncidences.row B hx
  change (∑ r∈lengths B,deg B x r)=B.card-1 at row
  have upper : (∑ r∈(lengths B).erase d,deg B x r) ≤ ∑ _r∈(lengths B).erase d,(2:Nat) :=
    sum_le_sum (fun r _ => cap x hx r)
  have small : (∑ r∈(lengths B).erase d,deg B x r) ≤ ((lengths B).card-1)*2 := by
    simpa [card_erase_of_mem hd] using upper
  have col := sum_erase_add (lengths B) (fun r => deg B x r) hd
  have pos := card_pos.mpr ⟨d,hd⟩
  have edge := cap x hx d
  rw [row,size] at col
  omega

/-- With at most m lengths and 2m other sites, degree at most two forces
all distance distributions to agree. Hence all sites lie on the centroidal
circle, without using a polygon classification. -/
theorem concyclic {m : Nat} {B : Finset Plane} (size : B.card=2*m+1)
    (few : (lengths B).card≤m) (cap : ∀x∈B,∀d : ℝ,deg B x d≤2) :
    ∃ r : ℝ, ∀ x∈B, dist (center B) x=r := by
  have pos : 0<B.card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  refine ⟨dist (center B) z,?_⟩
  intro x hx
  apply equal_radius B pos
  rw [moment_rows B hx,moment_rows B hz]
  apply sum_congr rfl
  intro d hd
  rw [every_row_two size few cap x hx d hd,every_row_two size few cap z hz d hd]

theorem many_lengths {m : Nat} {B : Finset Plane} (size : B.card=2*m+1)
    (cap : ∀x∈B,∀d : ℝ,deg B x d≤2) : m≤(lengths B).card := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<B.card)
  have row := PinnedIncidences.row B hx
  change (∑ r∈lengths B,deg B x r)=B.card-1 at row
  have bound : (∑ r∈lengths B,deg B x r)≤∑ _r∈lengths B,(2:ℕ) :=
    sum_le_sum (fun r _ => cap x hx r)
  have numeric : (∑ r∈lengths B,deg B x r)≤(lengths B).card*2 := by simpa using bound
  rw [row,size] at numeric
  omega

end Erdos132.OddDiameterMoments
#print axioms Erdos132.OddDiameterMoments.equal_radius
#print axioms Erdos132.OddDiameterMoments.moment_rows
#print axioms Erdos132.OddDiameterMoments.every_row_two
#print axioms Erdos132.OddDiameterMoments.concyclic
