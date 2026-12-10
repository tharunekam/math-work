import ClassifierStripGeometry
import ClassifierSevenOverlap

/-! # Exact first-appearance labels of the four strip seeds.
The first six rungs are labeled from low to high. On the seventh the
two rail endpoints come first, then heights one, three and two.
Session sess-20261210-0059-a615. -/
namespace Cage70.Strip
open Finset

def color (a : Site) := decide ((a.1.val+a.2.val) % 2 = 1)

def tagNum (l r : Bool) (a : Site) : ℕ :=
  if a.1.val < 6 then (5 * a.1.val + a.2.val) / 2
  else match a.2.val with
    | 0 => 15
    | 1 => if l then 1 else 15
    | 2 => if l || r then 1 else 17
    | 3 => if r then 0 else if l then 15 else 16
    | _ => 16

def tag (l r : Bool) (a : Site) : Bool × Fin 35 :=
  (color a, Fin.ofNat 35 (tagNum l r a))

def Coincide (l r : Bool) (a b : Site) : Prop :=
  a = b ∨ (a.1 = 6 ∧ b.1 = 0 ∧ fit l r a.2 b.2) ∨
    (a.1 = 0 ∧ b.1 = 6 ∧ fit l r b.2 a.2)

instance (l r : Bool) (a b : Site) : Decidable (Coincide l r a b) := by
  unfold Coincide fit
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tag_eq (l r : Bool) (i j : Fin 7) (p q : Fin 5) :
    tag l r (i,p) = tag l r (j,q) ↔ Coincide l r (i,p) (j,q) := by
  revert l r i j p q
  decide +kernel

lemma extend_partial {ι β : Type*} (f g : ι → β) (S : Finset ι)
    (h : ∀ i ∈ S, ∀ j ∈ S, f i = f j ↔ g i = g j) :
    ∃ p : Equiv.Perm β, ∀ i ∈ S, p (f i) = g i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨p,hp⟩ := ih (fun i hi j hj =>
      h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    refine ⟨p.trans (Equiv.swap (p (f x)) (g x)),?_⟩
    intro i hi
    change Equiv.swap _ _ (p (f i)) = g i
    by_cases e : f i = f x
    · have k := (h i hi x (mem_insert_self _ _)).mp e
      rw [e,k,Equiv.swap_apply_left]
    · have ne : i ≠ x := fun q => e (congrArg f q)
      have fi := hp i ((mem_insert.mp hi).resolve_left ne)
      have ng : g i ≠ g x := fun u => e ((h i hi x (mem_insert_self _ _)).mpr u)
      rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne e) (by rw [fi]; exact ng), fi]

theorem relabel_tags {l r : Bool} {F : Site → Bool × Fin 35}
    (c : ∀ i, (F i).1 = color i)
    (eq : ∀ a b, F a = F b ↔ Coincide l r a b) :
    ∃ p : Bool → Equiv.Perm (Fin 35), ∀ i,
      (color i, p (color i) (tag l r i).2) = F i := by
  have side (s : Bool) : ∃ p : Equiv.Perm (Fin 35),
      ∀ i ∈ univ.filter (fun i => color i = s), p (tag l r i).2 = (F i).2 := by
    apply extend_partial (fun a => (tag l r a).2) (fun a => (F a).2)
    intro i hi j hj
    have col := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have tagcol : (tag l r i).1 = (tag l r j).1 := col
    have fc : (F i).1 = (F j).1 := by rw [c,c,col]
    have te : tag l r i = tag l r j ↔ Coincide l r i j := tag_eq l r i.1 j.1 i.2 j.2
    exact ⟨fun h => congrArg Prod.snd ((eq i j).mpr (te.mp (Prod.ext tagcol h))),
      fun h => congrArg Prod.snd (te.mpr ((eq i j).mp (Prod.ext fc h)))⟩
  choose p hp using side
  exact ⟨p,fun i => Prod.ext (c i).symm (hp _ i (mem_filter.mpr ⟨mem_univ _,rfl⟩))⟩

end Cage70.Strip
#print axioms Cage70.Strip.tag_eq
#print axioms Cage70.Strip.relabel_tags
