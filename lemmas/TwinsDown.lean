import TwinsTree
import ClassifierStripGirth

/-! # The fourth level is unambiguous in both trees
Session sess-20261210-0059-a615. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def parent (i : Fin 12) : V := Fin.ofNat 35 (4 + i.val / 2)
def arm (i : Fin 12) : V := Fin.ofNat 35 (1 + i.val / 4)
def active (b : Bool) (i : Fin 12) := b = false ∨ 2 ≤ i.val
instance (b : Bool) (i : Fin 12) : Decidable (active b i) := by unfold active; infer_instance
def branch (b : Bool) (i : Fin 12) := b = false ∨ i ≠ 0
instance (b : Bool) (i : Fin 12) : Decidable (branch b i) := by unfold branch; infer_instance

theorem leaf_inj (b : Bool) : Function.Injective (leaf b) := by
  intro i j
  revert b i j
  decide

theorem parent_pos (i : Fin 12) : (0 : V) ≠ parent i := by revert i; decide
theorem arm_ne (b : Bool) (i : Fin 12) : arm i ≠ leaf b i := by revert b i; decide
theorem active_ne (b : Bool) (i : Fin 12) (a : active b i) (j : Fin 12) :
    leaf b i ≠ parent j := by revert b i j; decide

variable {b : Bool} {R : Inc} {s : Bool} {i j : Fin 12} {x : V}

theorem Trees.up (t : Trees b R) (s : Bool) (i : Fin 12) : side R s 0 (arm i) = true :=
  t.one s ⟨i.val / 4,by omega⟩

theorem Trees.back (t : Trees b R) (s : Bool) (i : Fin 12) :
    side R s (parent i) (arm i) = true := by
  have e := t.two s ⟨i.val / 2,by omega⟩
  rw [side_flip] at e
  change side R s (parent i) (Fin.ofNat 35 (1 + (i.val / 2) / 2)) = true at e
  rw [Nat.div_div_eq_div_mul] at e
  exact e

theorem Trees.last (t : Trees b R) (s : Bool) (i : Fin 12) :
    side R s (parent i) (leaf b i) = true := t.three s i

theorem Trees.twoLink (t : Trees b R) (s : Bool) (i : Fin 12) :
    linked (side R s) 0 (parent i) :=
  ⟨parent_pos i,arm i,t.up s i,t.back s i⟩

def Down (b : Bool) (R : Inc) (s : Bool) (i : Fin 12) (x : V) : Prop :=
  parent i ≠ x ∧ side R s x (leaf b i) = true

instance (b : Bool) (R : Inc) (s : Bool) (i : Fin 12) (x : V) :
    Decidable (Down b R s i x) := by unfold Down; infer_instance

theorem Down.link (t : Trees b R) (u : Down b R s i x) :
    linked (side R s) x (parent i) := ⟨u.1.symm,leaf b i,u.2,t.last s i⟩

theorem Down.excludes (h : ValidInc 35 R) (t : Trees b R) (u : Down b R s i x) :
    (0 : V) ≠ x ∧ ¬ linked (side R s) 0 x := by
  have rev (x y : V) (e : side R s x y = true) : Adj R (s,x) (!s,y) :=
    ⟨show s ≠ !s by cases s <;> decide,e⟩
  exact four_leg h (rev _ _ (t.up s i)) (adj_symm (rev _ _ (t.back s i)))
    (rev _ _ (t.last s i)) (adj_symm (rev _ _ u.2))
    (fun e => parent_pos i (congrArg Prod.snd e))
    (fun e => arm_ne b i (congrArg Prod.snd e))
    (fun e => u.1 (congrArg Prod.snd e))

theorem Down.unique (h : ValidInc 35 R) (t : Trees b R)
    (u : Down b R s i x) (v : Down b R s j x) : i = j := by
  have e := (side_valid h s).sq 0 x _ _ (u.excludes h t).1 (t.twoLink s i)
    (u.link t) (t.twoLink s j) (v.link t)
  have f := t.last s j
  rw [← e] at f
  exact leaf_inj b ((side_valid h s).pair _ _ _ _ u.1 (t.last s i) u.2 f v.2)

theorem Down.noParent (h : ValidInc 35 R) (t : Trees b R)
    (u : Down b R s i x) (j : Fin 12) : x ≠ parent j := by
  intro e
  exact (u.excludes h t).2 (e.symm ▸ t.twoLink s j)

theorem Down.noRemote (t : Trees b R) (u : Down b R s i x) :
    ¬ distant (side R s) 0 x := fun d => d.2.2 (parent i)
      ⟨t.twoLink s i,u.1,leaf b i,t.last s i,u.2⟩

theorem down_two (h : ValidInc 35 R) (t : Trees b R) (s : Bool) (i : Fin 12) :
    (univ.filter (Down b R s i)).card = 2 := by
  let S := univ.filter fun y => side R s y (leaf b i) = true
  have eq : univ.filter (Down b R s i) = S.erase (parent i) := by
    ext x
    simp only [S,Down,mem_filter,mem_univ,true_and,mem_erase]
    exact and_congr ne_comm Iff.rfl
  have mem : parent i ∈ S := mem_filter.mpr ⟨mem_univ _,t.last s i⟩
  have sz : S.card = 3 := (side_valid h s).cols (leaf b i)
  exact (congrArg Finset.card eq).trans ((card_erase_of_mem mem).trans
    (congrArg (fun n : ℕ => n-1) sz))

end Cage70.Twins
#print axioms Cage70.Twins.Down.unique
#print axioms Cage70.Twins.Down.noRemote
#print axioms Cage70.Twins.down_two
