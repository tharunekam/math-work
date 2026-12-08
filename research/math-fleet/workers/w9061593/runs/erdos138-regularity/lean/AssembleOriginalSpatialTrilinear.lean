import OriginalPhysicalSpatialBox

namespace E138Regularity.PhysicalProbeSampling

def originalBiaffineValue {K : Type*} [CommRing K] (c : Fin 4 → K) (x y : K) : K :=
  c 0+x*c 1+y*c 2+(x*y)*c 3

def originalSpatialTrilinear {K : Type*} [CommRing K] (m : Fin 8 → K) (v : Fin 3 → K) : K :=
  m 0+v 0*m 1+v 1*m 2+(v 0*v 1)*m 3+
    v 2*(m 4+v 0*m 5+v 1*m 6+(v 0*v 1)*m 7)

/-- The two endpoint planes and two proper faces yield one physical
trilinear polynomial. The cyclic orientation of each original face is
explicit; all eight coefficients are fixed before the site is chosen. -/
theorem assemble_original_spatial_trilinear {K I : Type*} [Field K] (s t : K)
    (xy : Fin 4 → Bool × I → K) (yz zx : Fin 4 → I → K) :
    ∃ m : Fin 8 → I → K, ∀ (v : Fin 3 → K) i,
      originalBiaffineValue (fun j => yz j i) (v 1) (v 2)+
      originalBiaffineValue (fun j => zx j i) (v 2) (v 0)+
      ((t-v 2)/(t-s))*originalBiaffineValue (fun j => xy j (true,i)) (v 0) (v 1)+
      ((v 2-s)/(t-s))*originalBiaffineValue (fun j => xy j (false,i)) (v 0) (v 1)=
      originalSpatialTrilinear (fun j => m j i) v := by
  let offset (j : Fin 4) (i : I) := (t*xy j (true,i)-s*xy j (false,i))/(t-s)
  let slope (j : Fin 4) (i : I) := (xy j (false,i)-xy j (true,i))/(t-s)
  refine ⟨![fun i => yz 0 i+zx 0 i+offset 0 i,
    fun i => zx 2 i+offset 1 i,fun i => yz 1 i+offset 2 i,offset 3,
    fun i => yz 2 i+zx 1 i+slope 0 i,fun i => zx 3 i+slope 1 i,fun i => yz 3 i+slope 2 i,slope 3],?_⟩
  intro v i
  simp [originalBiaffineValue,originalSpatialTrilinear,offset,slope,div_eq_mul_inv] <;> ring

end E138Regularity.PhysicalProbeSampling
