import RegularRimRootSets
import ThirteenRegularExceptions

namespace Erdos132.ThirteenRegularShapes

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes)
open Erdos132.CyclicRimGeometry (complex)
open Erdos132.ThirteenRegularExceptions
open Erdos132.RegularRimRootSets (roots shape power_roots punctured)

def IsShape (f : Vertex ↪ Plane) (S : Set ℂ) : Prop :=
  ∃ c b : ℂ, b ≠ 0 ∧ Set.range (fun i => complex (f i)) = (fun x : ℂ => c+b*x) '' S

private theorem centre_range (f : Vertex ↪ Plane) {n : ℕ} (center : Vertex) (rim : Fin n → Vertex)
    (cover : ∀ i, i=center ∨ ∃ k, i=rim k) {C B : ℂ}
    (atCenter : complex (f center)=C) (u : ℂ)
    (atRim : ∀ k : Fin n, complex (f (rim k))=C+B*u^k.val) :
    Set.range (fun i => complex (f i)) =
      (fun x : ℂ => C+B*x) '' (insert 0 (Set.range (fun k : Fin n => u^k.val))) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    rcases cover i with rfl | ⟨k,rfl⟩
    · exact ⟨0,Set.mem_insert _ _,by simp [atCenter]⟩
    · exact ⟨u^k.val,Set.mem_insert_of_mem _ ⟨k,rfl⟩,(atRim k).symm⟩
  · rintro ⟨z,hz,rfl⟩
    rcases (Set.mem_insert_iff.mp hz) with rfl | ⟨k,rfl⟩
    · exact ⟨center,by simpa using atCenter⟩
    · exact ⟨rim k,atRim k⟩

theorem dodecagon (f : Vertex ↪ Plane) (v : ℕ → ℝ) (real : Realizes word151 f v) :
    IsShape f (shape 12 true false) := by
  obtain ⟨C,B,u,center,ne,period,first,measured⟩ := orbit151 f v real
  let h : IsPrimitiveRoot u 12 := IsPrimitiveRoot.mk_of_lt u (by decide) period first
  have cov : ∀ i : Vertex, i=9 ∨ ∃ k : Fin 12, i=rim151 k.val := by decide +kernel
  have equality := centre_range f 9 (fun k : Fin 12 => rim151 k.val) cov center.symm u measured
  rw [power_roots h] at equality
  refine ⟨C,B,ne,?_⟩
  simpa [shape] using equality

theorem punctured_thirteen (f : Vertex ↪ Plane) (v : ℕ → ℝ) (real : Realizes word213 f v) :
    IsShape f (shape 13 true true) := by
  obtain ⟨C,B,u,center,ne,period,diff,measured⟩ := orbit213 f v real
  have h : IsPrimitiveRoot u 13 := isPrimitiveRoot_of_mem_nthRootsFinset (by decide)
    ((Polynomial.mem_nthRootsFinset (by decide : 0 < 13) (1 : ℂ)).mpr period) diff
  have cov : ∀ i : Vertex, i=12 ∨ ∃ k : Fin 12, i=rim213 k.val := by decide +kernel
  have equality := centre_range f 12 (fun k : Fin 12 => rim213 k.val) cov center.symm u measured
  have missing := punctured (n:=13) (by decide) h
  change Set.range (fun k : Fin 12 => u^k.val) = (fun x : ℂ => u^12*x) '' (roots 13 \ {1}) at missing
  rw [missing] at equality
  have un : u≠0 := by intro z; simpa [z] using period
  refine ⟨C,B*u^12,mul_ne_zero ne (pow_ne_zero 12 un),?_⟩
  rw [equality]
  simp only [shape,if_true,Set.singleton_union]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨y,hy,rfl⟩
    · exact ⟨0,Set.mem_insert _ _,by simp⟩
    · exact ⟨y,Set.mem_insert_of_mem _ hy,by ring⟩
  · rintro ⟨z,hz,rfl⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨0,Set.mem_insert _ _,by simp⟩
    · exact ⟨u^12*z,Set.mem_insert_of_mem _ ⟨z,hz,rfl⟩,by ring⟩

theorem tridecagon (f : Vertex ↪ Plane) (v : ℕ → ℝ) (real : Realizes word214 f v) :
    IsShape f (shape 13 false false) := by
  obtain ⟨C,B,u,ne,period,first,measured⟩ := orbit214 f v real
  have h : IsPrimitiveRoot u 13 := IsPrimitiveRoot.mk_of_lt u (by decide) period first
  have cov : ∀ i : Vertex, ∃ k : Fin 13, i=rim214 k.val := by decide +kernel
  refine ⟨C,B,ne,?_⟩
  have same : Set.range (fun i => complex (f i)) =
      (fun x : ℂ => C+B*x) '' Set.range (fun k : Fin 13 => u^k.val) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨k,rfl⟩ := cov i
      exact ⟨u^k.val,⟨k,rfl⟩,(measured k).symm⟩
    · rintro ⟨x,⟨k,rfl⟩,rfl⟩
      exact ⟨rim214 k.val,measured k⟩
  rw [power_roots h] at same
  simpa [shape] using same

end Erdos132.ThirteenRegularShapes
#print axioms Erdos132.ThirteenRegularShapes.dodecagon
#print axioms Erdos132.ThirteenRegularShapes.punctured_thirteen
#print axioms Erdos132.ThirteenRegularShapes.tridecagon
