module
public import ProjectionDescent
public section

namespace Erdos132.Coverage.ProjectionReroot

open Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionCovered
open Erdos132.Coverage.ProjectionCell

@[expose] def ofSeven (i : Fin 7) : Fin 9 := ⟨i.val, by omega⟩

@[expose] def liftSeven (p : Fin 7 → Fin 7) (i : Fin 9) : Fin 9 :=
  if h : i.val < 7 then ofSeven (p ⟨i.val, h⟩) else i

theorem liftSeven_inj (p : Fin 7 → Fin 7) (inj : ∀ a b, p a = p b → a = b) :
    ∀ a b, liftSeven p a = liftSeven p b → a = b := by
  intro a b eq
  have same := congrArg Fin.val eq
  by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7
  · simp only [liftSeven, ha, hb, dite_true, ofSeven] at same
    exact Fin.ext (congrArg (fun i : Fin 7 => i.val) (inj _ _ (Fin.ext same)))
  · have bound := (p ⟨a.val, ha⟩).isLt
    simp only [liftSeven, ha, hb, dite_true, dite_false, ofSeven] at same
    omega
  · have bound := (p ⟨b.val, hb⟩).isLt
    simp only [liftSeven, ha, hb, dite_true, dite_false, ofSeven] at same
    omega
  · simpa only [liftSeven, ha, hb, dite_false] using eq

@[expose] def rotate (v : Fin 3) (i : Fin 9) : Fin 9 :=
  if i.val < 6 then i else ⟨6+(i.val-6+v.val)%3, by omega⟩

theorem rotate_inj : ∀ v a b, rotate v a = rotate v b → a = b := by decide

theorem rotate_old : ∀ v i, rotate v (ofSeven i) = singleSite v i := by decide

theorem old_lift (p : Fin 7 → Fin 7) (a : Fin 6) :
    liftSeven p (ProfileReindex.old a) = ofSeven (p a.castSucc) := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

@[expose] def pick (t : Triple) (v : Fin 3) : Profile :=
  if v = 0 then t.x else if v = 1 then t.y else t.z

set_option maxHeartbeats 2000000 in
theorem single_edge (parent : Nat) (t : Triple) (v : Fin 3) (a b : Fin 7) (ne : a ≠ b) :
    ambient parent t (singleSite v a) (singleSite v b) =
      graph (extensions false parent 0 (pick t v).val 0) a b := by
  have hv : v=0 ∨ v=1 ∨ v=2 := by omega
  have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  have hb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  rcases hv with rfl | rfl | rfl <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | exact (ne rfl).elim

/-- A checked seven-site permutation and two inverse palettes fix the lower six-site root.
The data depend only on the current root and one incoming profile. -/
@[expose] def Valid (parent lower : Nat) (x : Profile) (word inverse : Nat) : Prop :=
  let p := site (m:=7) (by decide : 0<7) word
  let perm := colour word
  let undo := fun c : Fin 4 => digit inverse c.val
  (∀ a b, p a = p b → a = b) ∧ (∀ c, perm (undo c) = c) ∧ (∀ c, undo (perm c) = c) ∧
    ∀ a b : Fin 6, a < b →
      graph (extensions false parent 0 x.val 0) (p a.castSucc) (p b.castSucc) = perm (packed 6 lower a b)

instance (parent lower : Nat) (x : Profile) (word inverse : Nat) : Decidable (Valid parent lower x word inverse) := by
  unfold Valid
  infer_instance

theorem inside (parent lower : Nat) (t : Triple) (v : Fin 3) (word inverse : Nat)
    (valid : Valid parent lower (pick t v) word inverse) :
    ∃ t' : Triple, Embeds (ambient lower t') (ambient parent t) := by
  let p := site (m:=7) (by decide : 0<7) word
  let perm := colour word
  let undo := fun c : Fin 4 => digit inverse c.val
  rcases valid with ⟨pinj, forward, backward, edges⟩
  let f := fun a => rotate v (liftSeven p a)
  apply ProjectionDescent.embedded_reroot (ambient parent t) (ProfileReindex.symmetric parent t) lower
    f (fun a b e => liftSeven_inj p pinj a b (rotate_inj v _ _ e)) perm undo
    (fun a b e => (backward a).symm.trans ((congrArg undo e).trans (backward b))) forward backward
  intro a b lt
  have ne : p a.castSucc ≠ p b.castSucc := by
    intro eq
    exact (show a ≠ b by omega) (Fin.ext (congrArg (fun i : Fin 7 => i.val) (pinj _ _ eq)))
  change ambient parent t (rotate v (liftSeven p (ProfileReindex.old a)))
    (rotate v (liftSeven p (ProfileReindex.old b))) = _
  rw [old_lift, old_lift, rotate_old, rotate_old]
  exact (single_edge parent t v _ _ ne).trans (edges a b lt)

end Erdos132.Coverage.ProjectionReroot

#print axioms Erdos132.Coverage.ProjectionReroot.inside
