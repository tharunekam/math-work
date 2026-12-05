import Mathlib

/-! Integral exactness of a transposed segment of a finite free complex. The
extra map on the right gives a splitting of the image of the middle map,
which cannot be inferred from exactness at only the first middle term. -/
namespace W112.IntegralTranspose

open LinearMap

variable {R : Type*} [CommRing R] {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module R A] [Module R B] [Module R C] [Module R D]

/-- A projective image lets its elements be lifted linearly to representatives. -/
theorem image_section (g : B →ₗ[R] C) [Module.Projective R (LinearMap.range g)] :
    ∃ s : LinearMap.range g →ₗ[R] B, ∀ z, g (s z) = z.val := by
  have surj : Function.Surjective g.rangeRestrict := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  obtain ⟨s,hs⟩ := Module.projective_lifting_property g.rangeRestrict
    (LinearMap.id : LinearMap.range g →ₗ[R] LinearMap.range g) surj
  exact ⟨s, fun z => congrArg Subtype.val (DFunLike.congr_fun hs z)⟩

/-- If two consecutive terms are exact and their outgoing images are
projective, the reversed segment on integral functionals is exact. -/
theorem exact_dual_segment (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D)
    [Module.Projective R (LinearMap.range g)] [Module.Projective R (LinearMap.range h)]
    (fg : Function.Exact f g) (gh : Function.Exact g h) :
    Function.Exact g.dualMap f.dualMap := by
  obtain ⟨s,gs⟩ := image_section g
  obtain ⟨t,ht⟩ := image_section h
  let d : C →ₗ[R] C := LinearMap.id - t.comp h.rangeRestrict
  have live (c : C) : d c ∈ LinearMap.range g := by
    apply (gh (d c)).mp
    change h (c - t (h.rangeRestrict c)) = 0
    rw [map_sub,ht]
    exact sub_self _
  let p : C →ₗ[R] LinearMap.range g := d.codRestrict (LinearMap.range g) live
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

/-- The image projectivity assumptions hold over any PID, including ℤ, when the
last two modules are finite free. The first two modules can be arbitrary. -/
theorem finite_free_dual_exact [IsDomain R] [IsPrincipalIdealRing R] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D)
    [Module.Free R C] [Module.Finite R C] [Module.Free R D] [Module.Finite R D]
    (fg : Function.Exact f g) (gh : Function.Exact g h) :
    Function.Exact g.dualMap f.dualMap := exact_dual_segment f g h fg gh

end W112.IntegralTranspose
