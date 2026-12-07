prelude
import RamseyPaleyAllMasks
import RamseyPaleyMaskArithmetic
import Init.Data.List.Nat.Sum

namespace Erdos77PaleyEnumeration

open Erdos77PaleyAllMasks Erdos77PaleyMaskArithmetic Erdos77PaleyPatternUnion
open Erdos77PaleyRimLists Erdos77PaleyPerfectHash

private def fibers {α γ : Type} {β : α → Type} (A : List α)
    (B : (a : α) → List (β a)) (J : (a : α) → β a → γ) :=
  A.flatMap (fun a => (B a).map (J a))

private theorem length_fibers {α γ : Type} {β : α → Type} (A : List α)
    (B : (a : α) → List (β a)) (J : (a : α) → β a → γ) :
    (fibers A B J).length=(A.map (fun a => (B a).length)).sum := by
  simp only [fibers,List.length_flatMap,List.length_map]

private theorem nodup_fibers {α γ : Type} {β : α → Type} (A : List α) (ha : A.Nodup)
    (B : (a : α) → List (β a)) (hb : ∀ a, (B a).Nodup)
    (J : (a : α) → β a → γ) (inj : ∀ a, Function.Injective (J a))
    (key : γ → α) (recover : ∀ a b, key (J a b)=a) : (fibers A B J).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact List.pairwise_map.mpr ((hb a).imp (fun h e => h (inj a e)))
  · apply ha.imp
    intro a b ne u hu v hv eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
    exact ne ((recover a x).symm.trans ((congrArg key eq).trans (recover b y)))

private def prepend {q s} (a : Fin q) (p : Fin s → Fin q) : Fin (s+1) → Fin q := Fin.cases a p

def tuples (q : Nat) : (s : Nat) → List (Fin s → Fin q)
  | 0 => [fun i => Fin.elim0 i]
  | s+1 => fibers (List.finRange q) (fun _ => tuples q s) prepend

theorem tuples_length (q s : Nat) : (tuples q s).length=q^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [tuples,length_fibers]
    simp only [ih,List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.pow_succ]
    exact Nat.mul_comm _ _

private theorem tuples_nodup (q s : Nat) : (tuples q s).Nodup := by
  induction s with
  | zero => simp [tuples]
  | succ s ih =>
    apply nodup_fibers _ (List.nodup_finRange q) _ (fun _ => ih) _ _ (fun p => p 0) _
    · intro a x y eq
      exact funext (fun j => congrFun eq j.succ)
    · intro a b; rfl

private def messages (m t : Nat) : List (Message m t) :=
  fibers (List.finRange m) (fun _ => tuples 5 t) Prod.mk

private theorem messages_length (m t : Nat) : (messages m t).length=m*5^t := by
  rw [messages,length_fibers]
  simp only [tuples_length,List.map_const',List.sum_replicate_nat,List.length_finRange]

private theorem messages_nodup (m t : Nat) : (messages m t).Nodup :=
  nodup_fibers _ (List.nodup_finRange m) _ (fun _ => tuples_nodup 5 t) _
    (fun _ _ _ h => congrArg Prod.snd h) Prod.fst (fun _ _ => rfl)

abbrev Inputs (s : Nat) := (p : Pattern s) × Message (hashRows (pairs p)) (pairs p)

/-- Executable enumeration of the actual encoder's dependent message type. -/
def inputs (s : Nat) : List (Inputs s) :=
  fibers (tuples 3 s) (fun p => messages (hashRows (pairs p)) (pairs p)) Sigma.mk

theorem inputs_nodup (s : Nat) : (inputs s).Nodup := by
  apply nodup_fibers _ (tuples_nodup 3 s) _ (fun _ => messages_nodup _ _) _ _ Sigma.fst _
  · intro a x y h
    cases h
    rfl
  · intro a b; rfl

private theorem rim_prepend {s} (a : Fin 3) (p : Pattern s) :
    (rim (prepend a p)).length=(if a=0 then 1 else 0)+(rim p).length := by
  by_cases ha : a=0
  · subst a
    simp [rim,List.finRange_succ,List.filter_map,Function.comp_def,prepend,Nat.add_comm]
  · simp [rim,List.finRange_succ,List.filter_map,Function.comp_def,prepend,ha]

private theorem sum_patterns (s r : Nat) :
    ((tuples 3 s).map (fun p => pay (r+(rim p).length))).sum=mass pay s r := by
  induction s generalizing r with
  | zero => simp [tuples,rim,mass]
  | succ s ih =>
    rw [tuples]
    have range3 : List.finRange 3=[0,1,2] := by decide
    simp only [fibers,range3,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_append,List.map_map,Function.comp_def,rim_prepend,List.sum_append_nat]
    simp only [if_true,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,
      if_false,Nat.zero_add,←Nat.add_assoc,ih,mass]
    omega

theorem inputs_length (s : Nat) : (inputs s).length=mass pay s 0 := by
  rw [inputs,length_fibers]
  simpa only [messages_length,pairs,pay,Nat.zero_add] using sum_patterns s 0

/-- An explicit index table retrieves exactly the prescribed number of distinct
messages. It can be used directly by the all-mask encoder. -/
theorem indexed_inputs (s : Nat) : ∃ lookup : Fin (mass pay s 0) → Inputs s,
    Function.Injective lookup := by
  let lookup (i : Fin (mass pay s 0)) := (inputs s)[i.val]'(by rw [inputs_length]; exact i.isLt)
  refine ⟨lookup,?_⟩
  intro i j eq
  exact Fin.ext ((List.getElem_inj (inputs_nodup s)).mp eq)

end Erdos77PaleyEnumeration
#print axioms Erdos77PaleyEnumeration.tuples_length
#print axioms Erdos77PaleyEnumeration.inputs_nodup
#print axioms Erdos77PaleyEnumeration.inputs_length
#print axioms Erdos77PaleyEnumeration.indexed_inputs
