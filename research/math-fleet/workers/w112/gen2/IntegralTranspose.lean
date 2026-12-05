import Mathlib

/-! Integral exactness of a transposed segment of a finite free complex. The
extra map on the right gives a splitting of the image of the middle map,
which cannot be inferred from exactness at only the first middle term. -/
namespace W112.IntegralTranspose

open LinearMap

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module ℤ A] [Module ℤ B] [Module ℤ C] [Module ℤ D]

/-- A projective image lets its elements be lifted linearly to representatives. -/
theorem image_section (g : B →ₗ[ℤ] C) [Module.Projective ℤ (LinearMap.range g)] :
    ∃ s : LinearMap.range g →ₗ[ℤ] B, ∀ z, g (s z) = z.val := by
  have surj : Function.Surjective g.rangeRestrict := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨s,hs⟩ := Module.projective_lifting_property g.rangeRestrict
    (LinearMap.id : LinearMap.range g →ₗ[ℤ] LinearMap.range g) surj
  exact ⟨s, fun z => congrArg Subtype.val (DFunLike.congr_fun hs z)⟩

/-- If two consecutive terms are exact and their outgoing images are
projective, the reversed segment on integral functionals is exact. -/
theorem exact_dual_segment (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : C →ₗ[ℤ] D)
    [Module.Projective ℤ (LinearMap.range g)] [Module.Projective ℤ (LinearMap.range h)]
    (fg : Function.Exact f g) (gh : Function.Exact g h) :
    Function.Exact g.dualMap f.dualMap := by
  obtain ⟨s,gs⟩ := image_section g
  obtain ⟨t,ht⟩ := image_section h
  let d : C →ₗ[ℤ] C := LinearMap.id - t.comp h.rangeRestrict
  have live (c : C) : d c ∈ LinearMap.range g := by
    apply (gh (d c)).mp
    change h (c - t (h.rangeRestrict c)) = 0
    rw [map_sub,ht]
    exact sub_self _
  let p : C →ₗ[ℤ] LinearMap.range g := d.codRestrict (LinearMap.range g) live
  have pg (b : B) : (p (g b)).val = g b := by
    change g b - t (h.rangeRestrict (g b)) = g b
    have z : h (g b)=0 := (gh _).mpr ⟨b,rfl⟩
    have e : h.rangeRestrict (g b) = 0 := Subtype.ext z
    rw [e,map_zero,sub_zero]
  intro ell
  constructor
  · intro z
    have kill (x : A) : ell (f x) = 0 := DFunLike.congr_fun z x
    refine ⟨(ell.comp s).comp p,?_⟩
    ext b
    change ell (s (p (g b))) = ell b
    have zero : g (s (p (g b)) - b) = 0 := by rw [map_sub,gs,pg,sub_self]
    obtain ⟨a,ha⟩ := (fg _).mp zero
    have eq : ell (s (p (g b)) - b) = 0 := by rw [←ha];exact kill a
    exact sub_eq_zero.mp (by simpa only [map_sub] using eq)
  · rintro ⟨eta,rfl⟩
    ext a
    change eta (g (f a)) = 0
    rw [(fg _).mpr ⟨a,rfl⟩,map_zero]

/-- The image projectivity assumptions hold automatically over ℤ when the
last two modules are finite free. The first two modules can be arbitrary. -/
theorem finite_free_dual_exact (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : C →ₗ[ℤ] D)
    [Module.Free ℤ C] [Module.Finite ℤ C] [Module.Free ℤ D] [Module.Finite ℤ D]
    (fg : Function.Exact f g) (gh : Function.Exact g h) :
    Function.Exact g.dualMap f.dualMap := exact_dual_segment f g h fg gh

end W112.IntegralTranspose
