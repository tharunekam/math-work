import W51WallImageDensity

/-! For all but a geometrically shrinking family of finite outputs,
the existence of any finite k-step predecessor is independent of the
whole forcing history. This quantifies over every driver at once. -/
namespace W51.WallDriverIndependence

open W51.WallImageDensity W51.WallIntegerFibre W51.WallFibreExceptions

private theorem transfer (w v : Nat → Bool) (M k m r y : Nat) (positive : 0<k)
    (width : M+k=r+5*k*m) (outside : y∉bank (2^(5*k)) (missing k) (2^r) m)
    (hit : y∈outputs w M k) : y∈outputs v M k := by
  obtain ⟨x,hx,rfl⟩ := (output_spec w M k y).mp hit
  obtain ⟨z,hz,eq⟩ := all_codes_forced w v M k m r x positive width hx outside 0 (Nat.two_pow_pos _)
  exact (output_spec v M k _).mpr ⟨z,hz,congrArg Prod.fst eq⟩

theorem forcing_iff (w v : Nat → Bool) (M k m r y : Nat) (positive : 0<k)
    (width : M+k=r+5*k*m) (outside : y∉bank (2^(5*k)) (missing k) (2^r) m) :
    y∈outputs w M k ↔ y∈outputs v M k :=
  ⟨transfer w v M k m r y positive width outside,transfer v w M k m r y positive width outside⟩

/-- Every row capable of distinguishing any pair of temporal forcing
histories belongs to one common finite exceptional dictionary. -/
theorem distinguishers (M k m r : Nat) (positive : 0<k) (width : M+k=r+5*k*m) :
    ∃ bad : List Nat, bad.length=2^r*(2^(5*k)-1)^m ∧
      ∀ y, (∃ w v : Nat → Bool, y∈outputs w M k ∧ y∉outputs v M k) → y∈bad := by
  refine ⟨bank (2^(5*k)) (missing k) (2^r) m,bank_length _ _ _ _ (missing_bound _),?_⟩
  rintro y ⟨w,v,good,absent⟩
  apply Classical.byContradiction
  intro outside
  exact absent ((forcing_iff w v M k m r y positive width outside).mp good)

#print axioms forcing_iff
#print axioms distinguishers
end W51.WallDriverIndependence
