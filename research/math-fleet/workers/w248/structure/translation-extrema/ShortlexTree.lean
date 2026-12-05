import Init

namespace MO515077.ShortlexTree

inductive Kind where
  | translation | rotation

/-- Each translation-ending prefix has a slot of either type. A
rotation-ending prefix has only its forced translation slot. Empty
subtrees represent geodesic words removed by quotient identifications. -/
inductive Tree : Kind → Type where
  | empty {k : Kind} : Tree k
  | translation (stay : Tree .translation) (turn : Tree .rotation) : Tree .translation
  | rotation (continueWith : Tree .translation) : Tree .rotation

def sphere {k : Kind} (t : Tree k) (d : Nat) : Nat :=
  match t, d with
  | .empty, _ => 0
  | .translation _ _, 0 => 1
  | .rotation _, 0 => 1
  | .translation a b, n+1 => sphere a n + sphere b n
  | .rotation a, n+1 => sphere a n

private theorem origin_bound {k : Kind} (t : Tree k) : sphere t 0 ≤ 1 := by
  cases t <;> simp [sphere]

private theorem first_translation (t : Tree .translation) :
    sphere t 1 ≤ 2 * sphere t 0 := by
  cases t with
  | empty => decide
  | translation a b =>
    have ha := origin_bound a
    have hb := origin_bound b
    simp only [sphere]
    omega

private theorem first_rotation (t : Tree .rotation) : sphere t 1 ≤ sphere t 0 := by
  cases t with
  | empty => decide
  | rotation a => exact origin_bound a

/-- Every pruned finite prefix tree satisfying the signed-direction
rules in the projective shortlex language obeys this exact local bound. -/
theorem fibonacci {k : Kind} (t : Tree k) (d : Nat) :
    sphere t (d+2) ≤ sphere t (d+1) + sphere t d := by
  induction t generalizing d with
  | empty => simp [sphere]
  | translation a b iha ihb =>
    cases d with
    | zero =>
      have ha := first_translation a
      have hb := first_rotation b
      have z := origin_bound a
      change sphere a 1 + sphere b 1 ≤ sphere a 0+sphere b 0+1
      omega
    | succ j =>
      have ha := iha j
      have hb := ihb j
      change sphere a (j+2)+sphere b (j+2) ≤
        (sphere a (j+1)+sphere b (j+1))+(sphere a j+sphere b j)
      omega
  | rotation a ih =>
    cases d with
    | zero =>
      have ha := first_translation a
      have z := origin_bound a
      change sphere a 1 ≤ sphere a 0+1
      omega
    | succ j => exact ih j

/-- A finite collection of unrelated initial prefixes retains the same
recurrence, with no symmetry or regularity required of their descendants. -/
def forestSphere (forest : List (Sigma Tree)) (d : Nat) : Nat :=
  (forest.map (fun t => sphere t.2 d)).sum

theorem forest_fibonacci (forest : List (Sigma Tree)) (d : Nat) :
    forestSphere forest (d+2) ≤ forestSphere forest (d+1) + forestSphere forest d := by
  induction forest with
  | nil => simp [forestSphere]
  | cons t ts ih =>
    have ht := fibonacci t.2 d
    change sphere t.2 (d+2) + forestSphere ts (d+2) ≤
      (sphere t.2 (d+1)+forestSphere ts (d+1))+(sphere t.2 d+forestSphere ts d)
    omega

#print axioms fibonacci
#print axioms forest_fibonacci

end MO515077.ShortlexTree
