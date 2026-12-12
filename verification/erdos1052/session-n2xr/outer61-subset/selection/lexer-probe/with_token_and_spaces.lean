import Init
namespace Outer61LexicalProbe
private def level (i : Nat) := i + 1
private def kids (_ : Nat) : List Nat := []
notation:25 a:24 " <i " b:25 => Nat.lt a b
private abbrev ok (i : Nat) : Prop :=
  0 < level i ∧ (∀ j∈kids i, j < i ∧ level j+1=level i) ∧
  True
end Outer61LexicalProbe
