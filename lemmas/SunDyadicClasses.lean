prelude
import lemmas.SunBaseNineFamily

/-! The single pair of residue classes used to count many distinct
values with the exact minimum 3125. -/
namespace SunBaseNine.Family
open CoverBudget SunChannel3125

private theorem member_divides_product (m : Nat) {ms : List Nat} (h : m ∈ ms) :
    m ∣ ms.prod := by
  induction ms with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | rest
    · exact Nat.dvd_mul_right ..
    · exact Nat.dvd_trans (ih rest) (Nat.dvd_mul_left ..)

theorem coordinate_modulus_positive (E : Nat) : 0<coordinateModulus E := by
  exact (moduli_product E) ▸ List.prod_pos_iff_forall_pos_nat.mpr (moduli_positive E)

private theorem norm_congr {G T x y a b : Nat} (hx : x%G=a%G) (hy : y%G=b%G) :
    (T+x^2+y^2)%G=(T+a^2+b^2)%G := by
  have sq (z w : Nat) (hh : z%G=w%G) : z^2%G=w^2%G :=
    (Nat.pow_mod z 2 G).trans ((congrArg (fun u : Nat => u^2%G) hh).trans
      (Nat.pow_mod w 2 G).symm)
  have add (q r u v : Nat) (h : q%G=r%G) (h' : u%G=v%G) :
      (q+u)%G=(r+v)%G := by
    exact (Nat.add_mod q u G).trans ((congrArg (fun z : Nat => (z+u%G)%G) h).trans ((congrArg (fun w : Nat => (r%G+w)%G) h').trans
      (Nat.add_mod r v G).symm))
  exact add (T+x^2) (T+a^2) (y^2) (b^2)
    (add T T (x^2) (a^2) rfl (sq x a hx)) (sq y b hy)

/-- All pairs in the two fixed coordinate classes give the same family
of congruences. The size cutoff removes the last second-root-250 channel. -/
theorem eventual_coordinate_classes :
    ∃ E₀ : Nat, ∀ E ≥ E₀, ∃ a b : Nat, ∀ x y : Nat,
      x % coordinateModulus E = a % coordinateModulus E →
      y % coordinateModulus E = b % coordinateModulus E →
      T+x^2+y^2 < 9^E → (T+x^2+y^2)%8=7 ∧ IsLeastSecond (T+x^2+y^2) 3125 := by
  obtain ⟨E₀,ready⟩ := eventual_controls
  refine ⟨E₀, ?_⟩
  intro E large
  obtain ⟨stops,a,b,_,_,targets⟩ := ready E large
  refine ⟨a,b, ?_⟩
  intro x y hx hy hi
  have norm := norm_congr (T:=T) hx hy
  apply least_from_constraints E x y hi stops
  intro c hc
  have m₁ : c.1 ∈ (constraints E).map Prod.fst :=
    List.mem_map.mpr ⟨c,hc,rfl⟩
  have m₂ : c.1 ∈ moduli E := (constraint_moduli E) ▸ m₁
  have dvd : c.1 ∣ coordinateModulus E :=
    (moduli_product E) ▸ member_divides_product c.1 m₂
  exact (Nat.mod_mod_of_dvd (T+x^2+y^2) dvd).symm.trans
    ((congrArg (fun z : Nat => z%c.1) norm).trans
      ((Nat.mod_mod_of_dvd (T+a^2+b^2) dvd).trans (targets c hc)))

set_option pp.universes false
#print axioms coordinate_modulus_positive
#print axioms eventual_coordinate_classes
end SunBaseNine.Family
