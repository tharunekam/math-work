prelude
import ConditionalOccupancy
import Init.Data.List.Erase
import Init.Data.List.Nat.Range

namespace W388ConditionalStock

/-- The ordinary list of permitted residue classes, after deleting each protected offset. -/
def available (q : Nat) : List Nat → List Nat
  | [] => List.range q
  | a::as => (available q as).erase a

private theorem available_nodup (q : Nat) (sites : List Nat) : (available q sites).Nodup := by
  induction sites with
  | nil => exact List.nodup_range
  | cons a as ih => exact ih.erase a

theorem mem_available (q : Nat) (sites : List Nat) (x : Nat) :
    x∈available q sites ↔ x<q ∧ x∉sites := by
  induction sites with
  | nil => simp only [available,List.mem_range,List.not_mem_nil,not_false_eq_true,and_true]
  | cons a as ih =>
    rw [available, (available_nodup q as).mem_erase_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨ne,hx,absent⟩
      exact ⟨hx,fun hit => hit.elim ne absent⟩
    · rintro ⟨hx,absent⟩
      exact ⟨fun e => absent (Or.inl e),hx,fun e => absent (Or.inr e)⟩

theorem length_available (q : Nat) (sites : List Nat) (distinct : sites.Nodup)
    (bounded : ∀ a∈sites, a<q) : (available q sites).length=q-sites.length := by
  induction sites with
  | nil => simp only [available,List.length_range,List.length_nil,Nat.sub_zero]
  | cons a as ih =>
    have nod := List.nodup_cons.mp distinct
    have h := (mem_available q as a).mpr ⟨bounded a (List.mem_cons_self ..),nod.1⟩
    rw [available,List.length_erase_of_mem h,ih nod.2 (fun x hx => bounded x (List.mem_cons_of_mem a hx))]
    simp only [List.length_cons]
    omega

private def prependAll (letters : List Nat) (tails : List (List Nat)) : List (List Nat) :=
  letters.flatMap (fun a => tails.map (fun t => a::t))

private theorem length_prependAll (letters : List Nat) (tails : List (List Nat)) :
    (prependAll letters tails).length=letters.length*tails.length := by
  induction letters with
  | nil => simp [prependAll]
  | cons c cs ih =>
    change ((tails.map (fun t => c::t))++prependAll cs tails).length=(_+1)*tails.length
    rw [List.length_append,List.length_map,ih,Nat.succ_mul,Nat.add_comm]

/-- Actual residue assignments, in the same order as the moduli. For a fixed list of
    protected positions below every modulus, allowed and enumerated rows agree. -/
def availableHistories (sites : List Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | q::qs => prependAll (available q sites) (availableHistories sites qs)

def lawful (sites : List Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | q::qs, c::cs => c<q ∧ (∀ x∈sites, x%q≠c) ∧ lawful sites qs cs
  | _, _ => False

private theorem mem_prependAll (letters : List Nat) (tails : List (List Nat)) (z : List Nat) :
    z∈prependAll letters tails ↔ ∃ a∈letters, ∃ t∈tails, a::t=z := by
  simp only [prependAll,List.mem_flatMap,List.mem_map]

theorem mem_availableHistories (sites moduli assignment : List Nat)
    (bounded : ∀ q∈moduli, ∀ x∈sites, x<q) :
    assignment∈availableHistories sites moduli ↔ lawful sites moduli assignment := by
  induction moduli generalizing assignment with
  | nil =>
    cases assignment <;> simp [availableHistories,lawful]
  | cons q qs ih =>
    have small := bounded q (List.mem_cons_self ..)
    have later (p : Nat) (hp : p∈qs) := bounded p (List.mem_cons_of_mem q hp)
    rw [availableHistories,mem_prependAll]
    cases assignment with
    | nil => simp [lawful]
    | cons c cs =>
      constructor
      · rintro ⟨a,ha,t,ht,e⟩
        have ac : a=c := (List.cons.inj e).1
        have tc : t=cs := (List.cons.inj e).2
        subst c
        subst cs
        have h := (mem_available q sites a).mp ha
        refine ⟨h.1,?_,(ih t later).mp ht⟩
        intro x hx
        rw [Nat.mod_eq_of_lt (small x hx)]
        intro e
        exact h.2 (e ▸ hx)
      · rintro ⟨hc,safe,tail⟩
        refine ⟨c,(mem_available q sites c).mpr ⟨hc,?_⟩,cs,(ih cs later).mpr tail,rfl⟩
        intro mem
        exact safe c mem (Nat.mod_eq_of_lt hc)

theorem count_availableHistories (sites moduli : List Nat) (distinct : sites.Nodup)
    (bounded : ∀ q∈moduli, ∀ x∈sites, x<q) :
    (availableHistories sites moduli).length=productAfter sites.length moduli := by
  induction moduli with
  | nil => rfl
  | cons q qs ih =>
    simp only [availableHistories, length_prependAll, productAfter,
      length_available q sites distinct (bounded q (List.mem_cons_self ..)),
      ih (fun p hp => bounded p (List.mem_cons_of_mem q hp))]

#print axioms mem_available
#print axioms length_available
#print axioms mem_availableHistories
#print axioms count_availableHistories

end W388ConditionalStock
