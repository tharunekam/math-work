import PureNumericDefault

/-! Remove individually verified numeric certificates from the original table,
retaining the order and the packed cell of each remaining base. -/

namespace WitegNumericRemainder324f
open WitegForest WitegNumericInstructions WitegRejectedCover

def accepts (m : Mode) (p : Nat × Nat) := test m p.1 p.2

theorem verify_zip (m : Mode) (ws cs : List Nat) (h : ws.length = cs.length) :
    verify m ws cs = (ws.zip cs).all (accepts m) := by
  induction ws generalizing cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => simp at h
  | cons w ws ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      change (test m w c && verify m ws cs) =
        (test m w c && (ws.zip cs).all (accepts m))
      rw [ih cs (by simpa using h)]

theorem remove_checked (m : Mode) (total good : List (Nat × Nat))
    (checked : good.all (accepts m) = true) :
    total.all (accepts m) = true ↔
      (total.filter (fun p => !(good.contains p))).all (accepts m) = true := by
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro p hp
    exact List.all_eq_true.mp h p (List.mem_filter.mp hp).1
  · intro h
    apply List.all_eq_true.mpr
    intro p hp
    by_cases hg : p ∈ good
    · exact List.all_eq_true.mp checked p hg
    · apply List.all_eq_true.mp h p
      exact List.mem_filter.mpr ⟨hp, by simp [hg]⟩

def thirty : List (Nat × Nat) := [
    (23609, 0x1b80fb5d6dfaeadbaf6bb68eb68ddabbb7b7aeef77bdf568ed7db6b5b28),
    (6073, 0xf007daeb6fd756c6defad1d6d1beaeedf77aeef77bdf568ed7db6b5b28),
    (19889, 0x780fbeafb6b6cd8dbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28),
    (10061, 0x1e00fb4076d7dabbad8fd756dbb475dad1b7b7bd777bef7d5a37db6b5b2e),
    (12889, 0x3c07df576b6f5f5f5affb56dbb47d6d1b7b7bd777bef7d5a37db6b5b2a),
    (13921, 0x3c07db5befabaeb18debedd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28),
    (19469, 0x3c01f6bac63aebd751baf5f57683ada3b5bdbdebbbddef7d5a37db6b5b2c),
    (20441, 0x1e03ed75b75e8fad6dd6eb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2f),
    (24029, 0x1e03efabadbdd6375d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2e),
    (18433, 0x780fbeafb6b6c360dbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28),
    (7949, 0x7803fb5d6fb58e36daea37d7d5da0eb68eb7b7bd777bef7d5a37db6b5b29),
    (17257, 0x7803ed75b18eaebad756dbb475d6d1b7b7bd777bef7d5d406fb6d7d5aed29),
    (22093, 0xf01f7d5dadb5f5d6babaeb5da0eb7568fab7b7bd777bef7d5a37db6b5b27),
    (7109, 0x780fefeaed6dfd7d6bffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28),
    (9769, 0x3c07df57f6d6dd75ddaffb56dbb47d6d1b7b7bd777bef7d5a37db6b5b2c),
    (19753, 0xf0007daf5b07ebab1bbfd5db41d77b5a0dbdbdebbbddef7d5a37db6b5b28),
    (20233, 0x7803ed756ebad8eba3ead7aeadb768ebad1b7b7bd777bef7d5a37db6b5b2b),
    (21821, 0x78037daebb5bf46eddbaef5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27),
    (21929, 0x3c07df576b6ebead75d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a),
    (21757, 0x780fbeaeb75afd7fdabaeb5da0eb7568fab7b7bd777bef7d5a37db6b5b27),
    (11801, 0x1e03efabb5b75d7f5fd6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b),
    (17189, 0xf01dbeefabedadbeeeaffdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b),
    (18041, 0x1e03efabedadbad68dbbabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2f),
    (20369, 0x1e00fed758c76bad7aea36f5f57683ada3b5bdbdebbbddef7d5a37db6b5b2b),
    (20693, 0x1e03fbfabb5b75d75d6bffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2c),
    (24473, 0xf01fdfd5d6dd75ebffed5badda3aed6d1b7b7bd777bef7d5a37db6b5b2b),
    (8929, 0x7803ed76b6fd756c75b6dbeda3ada37d5ddbeef5ddeef7bead1d7db6b5b28),
    (13537, 0x3c7d01f6badbadaebad756dbb475b46dedef5ddefbdf568ec6fb6d6beaed2e),
    (7001, 0xf01f6badf577aeafabadda009ef7abadf51b7b7bd777bef7d5a37db6b5b2c),
    (9221, 0x7803ab6bb75f6bafb5bf5f7bab6dda3aed1b7b7bd777bef7d5a37db6b5b2e)]

def previousThree : List (Nat × Nat) := [
    (10949, 0x1e03aebafbbeaed7d5beddb5f7fdd5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b),
    (15373, 0x780fed75b7fd58dd75afffb56df6bb68ebada36bdbdebbbddef7d5a37db6b5b2d),
    (15629, 0x780eff7fd5f7b5b433d6ebfffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b31)]

def original : List (Nat × Nat) := ordinaryRows.zip ordinaryCells
def remaining (good : List (Nat × Nat)) :=
  original.filter (fun p => !(good.contains p))

theorem exact_remainder (good : List (Nat × Nat)) (checked : good.all (accepts .ordinary) = true) :
    verify .ordinary ordinaryRows ordinaryCells = true ↔
      (remaining good).all (accepts .ordinary) = true := by
  rw [verify_zip .ordinary ordinaryRows ordinaryCells (by decide +kernel)]
  exact remove_checked .ordinary original good checked

set_option maxRecDepth 100000 in
theorem sizes : (remaining thirty).length = 819 ∧
    (remaining (thirty ++ previousThree)).length = 816 := by decide +kernel

#print axioms verify_zip
#print axioms remove_checked
#print axioms exact_remainder
#print axioms sizes
end WitegNumericRemainder324f
