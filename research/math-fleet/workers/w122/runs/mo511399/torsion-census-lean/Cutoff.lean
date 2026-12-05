import Init

namespace MO511399.Census

theorem square_gap {a b t : Int} (ha : 0<a) (hab : a≤b) (ht : 4*b≤t) :
    16*a*b ≤ t*t := by
  have u := Int.mul_nonneg (show 0≤b-a by omega) (show 0≤b by omega)
  have v := Int.mul_nonneg (show 0≤t-4*b by omega) (show 0≤t+4*b by omega)
  grind

theorem cutoff {a b x : Int} (ha : 1≤a) (hb : a<b) (hx : 1≤x)
    (h : a*b*x-b-2*a≤0 ∨ (a*b*x-b-2*a)^2<16*a*b) : a≤6 ∧ x≤4 := by
  let t := a*b*x-b-2*a
  have ab := Int.mul_pos (show 0<a by omega) (show 0<b by omega)
  have liftX (q : Int) (hq : q≤x) : q*a*b≤a*b*x := by
    have m := Int.mul_nonneg (show 0≤x-q by omega) (Int.le_of_lt ab)
    grind
  have contra (s : 4*b≤t) : False := by
    have u := square_gap (show 0<a by omega) (show a≤b by omega) s
    dsimp [t] at *
    grind
  constructor
  · by_cases hc : 7≤a
    · have v := Int.mul_nonneg (show 0≤a-7 by omega) (show 0≤b by omega)
      have w := liftX 1 hx
      exact False.elim (contra (by dsimp [t]; grind))
    · omega
  · by_cases hc : 5≤x
    · have w := liftX 5 hc
      by_cases is₁ : a=1
      · subst a
        have h₂ : 4*b-2≤t := by dsimp [t]; grind
        have b₂ := Int.mul_nonneg (show 0≤b-2 by omega) (show 0≤b by omega)
        have out := Int.mul_nonneg (show 0≤t-(4*b-2) by omega) (show 0≤t+(4*b-2) by omega)
        dsimp [t] at *
        grind
      · have v := Int.mul_nonneg (show 0≤a-2 by omega) (show 0≤5*b-2 by omega)
        exact False.elim (contra (by dsimp [t]; grind))
    · omega

theorem rational_pruning {a b c x z : Rat} (ha : 0<a) (hb : 0<b) (hbc : b<c)
    (dup : a*b*c*x-b*c-a*c-a*b ≤ 4*a*b*c*z) (torsion : z<0 ∨ a*b*z^2<1) :
    a*b*x-b-2*a≤0 ∨ (a*b*x-b-2*a)^2<16*a*b := by
  let h := a*b*x-b-2*a
  by_cases hh : h≤0
  · exact Or.inl hh
  · right
    have hc : 0<c := by grind
    have ab := Rat.mul_pos ha hb
    have v := Rat.mul_pos ha (show 0<c-b by grind)
    have e : 0 < c*(4*a*b*z-h) := by dsimp [h]; grind
    have d : 0 < 4*a*b*z-h := by
      by_cases q : 0 < 4*a*b*z-h
      · exact q
      · have neg := Rat.mul_nonneg (Rat.le_of_lt hc) (show 0≤h-4*a*b*z by grind)
        grind
    have zp : 0<z := by
      by_cases q : 0<z
      · exact q
      · have neg := Rat.mul_nonneg (Rat.le_of_lt ab) (show 0≤ -z by grind)
        grind
    have zsq : a*b*z^2<1 := by grind
    have w := Rat.mul_pos d (show 0<4*a*b*z+h by grind)
    have gap := Rat.mul_pos ab (show 0<1-a*b*z^2 by grind)
    change h^2<16*a*b
    grind

#print axioms rational_pruning
#print axioms cutoff
end MO511399.Census
