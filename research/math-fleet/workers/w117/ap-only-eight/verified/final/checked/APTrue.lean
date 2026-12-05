import APJoined
import APPlacements

namespace GreenAPWindow

theorem template_confirmed : TemplateExcluded :=
  fun _ hn hp => GreenAP256.templateEight hn hp

theorem all46 {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    AllExcluded f placements := all46_given_template template_confirmed hr hp

theorem placement_excluded {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f)
    {cells : List Nat} (hm : cells ∈ placements) : ¬ ∀ x ∈ cells, f x = true :=
  excluded_member (all46 hr hp) hm

end GreenAPWindow
#print axioms GreenAPWindow.template_confirmed
#print axioms GreenAPWindow.all46
#print axioms GreenAPWindow.placement_excluded
