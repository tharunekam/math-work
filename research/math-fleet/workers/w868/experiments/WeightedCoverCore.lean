module
prelude
public import W868Draft.CountedCoverSearch

@[expose] public section
namespace W868.PositiveCover

universe u v

def mass {C : Type u} : List (C × Nat) → Nat
  | [] => 0
  | (_,w) :: rest => w + mass rest

def charge {C : Type u} {A : Type v} (blocks : A → C → Bool) (s : A) :
    List (C × Nat) → Nat
  | [] => 0
  | (c,w) :: rest => (if blocks s c then w else 0) + charge blocks s rest

def load {C : Type u} {A : Type v} (blocks : A → C → Bool) : List A → List (C × Nat) → Nat
  | [], _ => 0
  | s :: xs, colors => charge blocks s colors + load blocks xs colors

private theorem separate {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (xs : List A) (c : C) (w : Nat) (colors : List (C × Nat)) :
    load blocks xs ((c,w)::colors) = load blocks xs [(c,w)] + load blocks xs colors := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [load,charge,ih]
    omega

private theorem hit_once {C : Type u} {A : Type v} {blocks : A → C → Bool}
    {xs : List A} {c : C} (w : Nat) {s : A} (inside : s ∈ xs) (hits : blocks s c = true) :
    w ≤ load blocks xs [(c,w)] := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil inside)
  | cons a xs ih =>
    rcases List.mem_cons.mp inside with rfl | tail
    · simp only [load,charge,hits,ite_true,Nat.add_zero]
      omega
    · have smaller := ih tail
      simp only [load]
      omega

private theorem hit_every {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (xs : List A) (colors : List (C × Nat))
    (hit : ∀ p ∈ colors, ∃ s ∈ xs, blocks s p.1 = true) :
    mass colors ≤ load blocks xs colors := by
  induction colors with
  | nil => exact Nat.zero_le _
  | cons p colors ih =>
    obtain ⟨s,mem,yes⟩ := hit p List.mem_cons_self
    have left := hit_once p.2 mem yes
    have right := ih (fun q hq => hit q (List.mem_cons_of_mem _ hq))
    rcases p with ⟨c,w⟩
    change w ≤ load blocks xs [(c,w)] at left
    rw [separate]
    change w + mass colors ≤ _
    omega

private theorem price_sum {C : Type u} {A : Type v} (blocks : A → C → Bool)
    (cost : A → Nat) (xs : List A) (colors : List (C × Nat)) (scale offset : Int)
    (price : ∀ s ∈ xs, (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset) :
    (load blocks xs colors : Int) ≤ scale * ((xs.map cost).sum : Int) + offset * (xs.length : Int) := by
  induction xs with
  | nil => simp [load]
  | cons a xs ih =>
    have head := price a List.mem_cons_self
    have tail := ih (fun s hs => price s (List.mem_cons_of_mem _ hs))
    simp only [load,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_succ,
      Int.mul_add,Int.mul_one]
    omega

/-- The certificate gives nonnegative integer weights as natural numbers.
A signed offset charges each attachment, and the total charge is bounded
using the exact attachment count. -/
theorem weighted_list {C : Type u} {A : Type v} {blocks : A → C → Bool}
    {cost : A → Nat} {pool : C → Prop} (xs : List A) (colors : List (C × Nat))
    (valid : ∀ p ∈ colors, pool p.1) (scale offset : Int) (budget : Nat)
    (scaleNonneg : 0 ≤ scale) (fits : (xs.map cost).sum ≤ budget)
    (price : ∀ s ∈ xs, (charge blocks s colors : Int) ≤ scale * (cost s : Int) + offset)
    (excess : scale * (budget : Int) + offset * (xs.length : Int) < (mass colors : Int)) :
    ∃ c, pool c ∧ ∀ s ∈ xs, blocks s c = false := by
  apply Classical.byContradiction
  intro missing
  have hit (p : C × Nat) (inside : p ∈ colors) : ∃ s ∈ xs, blocks s p.1 = true := by
    apply Classical.byContradiction
    intro nobody
    apply missing
    refine ⟨p.1,valid p inside,?_⟩
    intro s mem
    cases yes : blocks s p.1 with
    | false => rfl
    | true => exact False.elim (nobody ⟨s,mem,yes⟩)
  have lower := hit_every blocks xs colors hit
  have upper := price_sum blocks cost xs colors scale offset price
  have castFits : ((xs.map cost).sum : Int) ≤ (budget : Int) := by omega
  have monotone := Int.mul_le_mul_of_nonneg_left castFits scaleNonneg
  omega

end W868.PositiveCover

#print axioms W868.PositiveCover.weighted_list
