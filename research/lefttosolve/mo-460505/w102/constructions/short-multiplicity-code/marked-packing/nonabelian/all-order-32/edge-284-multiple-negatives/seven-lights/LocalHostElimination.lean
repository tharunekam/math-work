/- Point removal in a necessary family of incident hosts, over arbitrary types. -/
namespace MO460505.LocalHostElimination

variable {Point Center : Type}
abbrev Domain (Point : Type) := Point → Prop
abbrev Possible (Center Point : Type) := Center → Point → Domain Point → Prop

/-- Every real point must have a host at each center in the current domain. -/
def Supported (edge : Possible Center Point) (pool : Domain Point) : Domain Point :=
  fun p => pool p ∧ ∀ h, edge h p pool

/-- If admissible hosts persist when the domain expands, all actual points
    survive one parallel necessary-host deletion step. -/
theorem actual_survives (edge : Possible Center Point) (actual pool : Domain Point)
    (mono : ∀ h p (A B : Domain Point), (∀ x, A x → B x) → edge h p A → edge h p B)
    (inside : ∀ p, actual p → pool p)
    (saturated : ∀ h p, actual p → edge h p actual) :
    ∀ p, actual p → Supported edge pool p := by
  intro p hp
  exact ⟨inside p hp, fun h => mono h p actual pool inside (saturated h p hp)⟩

theorem empty_known_edge (edge : Possible Center Point) (actual pool : Domain Point)
    (mono : ∀ h p (A B : Domain Point), (∀ x, A x → B x) → edge h p A → edge h p B)
    (inside : ∀ p, actual p → pool p)
    (saturated : ∀ h p, actual p → edge h p actual)
    (h : Center) (p : Point) (known : actual p) (empty : ¬ edge h p pool) : False :=
  empty (mono h p actual pool inside (saturated h p known))

/-- A known edge which is empty after a parallel deletion rules out the realization. -/
theorem empty_after_one_round (edge : Possible Center Point) (actual pool : Domain Point)
    (mono : ∀ h p (A B : Domain Point), (∀ x, A x → B x) → edge h p A → edge h p B)
    (inside : ∀ p, actual p → pool p)
    (saturated : ∀ h p, actual p → edge h p actual)
    (h : Center) (p : Point) (known : actual p)
    (empty : ¬ edge h p (Supported edge pool)) : False :=
  empty_known_edge edge actual (Supported edge pool) mono
    (actual_survives edge actual pool mono inside saturated) saturated h p known empty

end MO460505.LocalHostElimination
