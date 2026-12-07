import Init.Omega

namespace NineteenSupportEnvelope

theorem eighteen_facets (e a : Int) (_ce : e≤486) (ca : 2*e+a≤1080)
    (tangent : 2*e+6*a≤1646) (at485 : e=485 → a≤108)
    (at486 : e=486 → a≤108) : e+a≤596 ∧ e+2*a≤709 := by
  by_cases x : e=486
  · have := at486 x
    omega
  by_cases y : e=485
  · have := at485 y
    omega
  by_cases z : e=484
  · omega
  by_cases w : e=483
  · omega
  by_cases v : e=482
  · omega
  omega

theorem nineteen_ceiling (e a : Int) (ordinary : e≤574)
    (_fork : 2*e+6*a≤1904) (transfer : 16*e+17*a≤19*596) : 2*e+a≤1273 := by omega

theorem remaining (e a : Int) (ordinary : e≤574) (large : 1271≤2*e+a)
    (fork : 2*e+6*a≤1904) (transfer : 16*e+17*a≤19*596) :
    (e=574 ∧ (a=123 ∨ a=124 ∨ a=125)) ∨
    (e=573 ∧ (a=125 ∨ a=126)) := by omega

theorem eighteen_facet_equality (e a : Int) (ce : e≤486)
    (tangent : 2*e+6*a≤1646) (at485 : e=485 → a≤108)
    (at486 : e=486 → a≤108) (eq : e+a=596) :
    (e=484 ∧ a=112) ∨ (e=483 ∧ a=113) := by
  by_cases x : e=486
  · have := at486 x
    omega
  by_cases y : e=485
  · have := at485 y
    omega
  omega

theorem sharp_pair_at_top (e a : Int) (ce : e≤574)
    (_fork : 2*e+6*a≤1904) (transfer : 16*e+17*a≤19*596)
    (eq : 2*e+a=1273) : e=574 ∧ a=125 := by omega

theorem next_facets (e a : Int) (ordinary : e≤574)
    (fork : 2*e+6*a≤1904) (transfer : 16*e+17*a≤19*596) :
    e+a≤699 ∧ e+2*a≤825 := by omega

theorem next_equality (e a : Int) (ordinary : e≤574) (fork : 2*e+6*a≤1904)
    (transfer : 16*e+17*a≤19*596) :
    (e+a=699 → (e=573 ∧ a=126) ∨ (e=574 ∧ a=125)) ∧
    (e+2*a=825 → (e=571 ∧ a=127) ∨ (e=573 ∧ a=126)) := by omega

end NineteenSupportEnvelope
