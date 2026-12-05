import APJoined
import APAnyPattern
import APFromModel
namespace Green17PureSix

private theorem inside : ∀ x ∈ GreenAP256.seed, x < 256 := by
  have h : GreenAP256.seed.all (fun x => decide (x < 256)) = true := by decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem excluded : GreenAPWindow.PatternExcluded GreenAP256.seed := by
  intro f hn hp
  exact GreenAP256.templateSix hn hp

theorem originalForward (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) (b : Fin 23) :
    ¬ ∀ y ∈ GreenAP256.seed.map (fun x => b.val + x), f y = true := by
  have p := GreenAPWindow.model_APs f hf
  exact GreenAPWindow.forward_pattern (b := b.val) inside excluded (by omega) p.1 p.2

theorem originalBackward (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) (b : Fin 23) :
    ¬ ∀ y ∈ GreenAP256.seed.map (fun x => b.val + (255-x)), f y = true := by
  have p := GreenAPWindow.model_APs f hf
  exact GreenAPWindow.backward_pattern (b := b.val) inside excluded (by omega) p.1 p.2

end Green17PureSix
#print axioms Green17PureSix.originalForward
#print axioms Green17PureSix.originalBackward
