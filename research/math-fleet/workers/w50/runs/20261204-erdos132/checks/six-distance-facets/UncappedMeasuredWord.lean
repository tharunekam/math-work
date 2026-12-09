import SevenPinObservedStars

namespace Erdos132.SevenPinGeometry
open Erdos132.SixPinMeasurements (Chart)
open Erdos132.SixPinRules (spoke)
open Erdos132.SixPinReadout (packed edgeList position read_edge)
open Erdos132.ReflectedPattern (digit colour)
open Erdos132.PackedSubword (Realizes)

def chooseTen (a b c : Fin 4) (i : Nat) : Fin 11 :=
  if i<7 then pin (Fin.ofNat 7 i) else if i=7 then outside a else if i=8 then outside b else outside c

def observerTag (w s t u ab ac bc i j : Nat) :=
  if j<7 then digit 7 w i j else if i<7 then spoke (if j=7 then s else if j=8 then t else u) i
  else if i=7 then (if j=8 then ab else ac) else bc

/-- Original three-bit triangular packing used by the signed lower-word tables. -/
def observerWord (n w s t u ab ac bc : Nat) :=
  packed ((edgeList (List.range n)).map (fun p=>observerTag w s t u ab ac bc p.1 p.2))

set_option maxHeartbeats 0 in
theorem chooseTen_injective : ∀a b c : Fin 4,[a,b,c].Nodup →
    Function.Injective (fun i : Fin 10=>chooseTen a b c i.val) := by decide

theorem ten_slots : ∀i j : Fin 10,i<j →
    (edgeList (List.range 10))[position 10 i j]?=some (i.val,j.val) := by decide

theorem observer_edge {A} (q : Chart A) {w : Nat} (given : Form q w) (a b c : Fin 4)
    {i j : Nat} (lt : i<j) (last : j<10) :
    observerTag w (code q a) (code q b) (code q c)
      (q.label (outside a) (outside b)).val (q.label (outside a) (outside c)).val
      (q.label (outside b) (outside c)).val i j =
      (q.label (chooseTen a b c i) (chooseTen a b c j)).val := by
  by_cases hj : j<7
  · have hi : i<7 := by omega
    simpa only [observerTag,chooseTen,if_pos hj,if_pos hi] using fixed_edge q given hi hj lt
  · by_cases hi : i<7
    · simp only [observerTag,chooseTen,if_neg hj,if_pos hi]
      by_cases first : j=7
      · simp only [if_pos first]
        exact ray q a hi
      · by_cases second : j=8
        · simp only [if_neg first,if_pos second]
          exact ray q b hi
        · simp only [if_neg first,if_neg second]
          exact ray q c hi
    · have which : i=7 ∨ i=8 := by omega
      rcases which with rfl|rfl
      · have endAt : j=8 ∨ j=9 := by omega
        rcases endAt with rfl|rfl <;> rfl
      · have endAt : j=9 := by omega
        subst j
        rfl

/-- The same measured chart simultaneously realizes all its eight-, nine- and ten-site
restrictions. This permits direct use of the already checked six-site subword maps. -/
theorem observer_realizes {A} (q : Chart A) {w : Nat} (given : Form q w) (a b c : Fin 4)
    (distinct : [a,b,c].Nodup) (n : Nat) (arity : n=8 ∨ n=9 ∨ n=10) :
    Realizes n 5 (observerWord n w (code q a) (code q b) (code q c)
      (q.label (outside a) (outside b)).val (q.label (outside a) (outside c)).val
      (q.label (outside b) (outside c)).val) := by
  let p : Fin n→Fin 11 := fun i=>chooseTen a b c i.val
  have bound : n≤10 := by omega
  have inj : Function.Injective p := by
    intro i j eq
    let i' : Fin 10:=⟨i.val,i.isLt.trans_le bound⟩
    let j' : Fin 10:=⟨j.val,j.isLt.trans_le bound⟩
    have hit : i'=j' := chooseTen_injective a b c distinct (show chooseTen a b c i'.val=chooseTen a b c j'.val from eq)
    exact Fin.ext (congrArg Fin.val hit)
  refine ⟨fun i=>q.site (p i),q.squared,q.squared_injective,q.squared_nonzero,?_⟩
  intro i j lt
  have indices : (edgeList (List.range n))[position n i j]?=some (i.val,j.val) := by
    rcases arity with rfl|rfl|rfl
    · exact Erdos132.SixPinReadout.eight_slots i j lt
    · exact Erdos132.SevenNormalization.nine_slots i j lt
    · exact ten_slots i j lt
  have small (u v : Nat) : observerTag w (code q a) (code q b) (code q c)
      (q.label (outside a) (outside b)).val (q.label (outside a) (outside c)).val
      (q.label (outside b) (outside c)).val u v<8 := by
    unfold observerTag
    split
    · exact Nat.mod_lt _ (by decide)
    · split
      · exact (Nat.mod_lt _ (by decide : 0<5)).trans (by decide)
      · split
        · split <;> exact (q.label _ _).isLt.trans (by decide)
        · exact (q.label _ _).isLt.trans (by decide)
  have lab : colour (k:=5) (observerWord n w (code q a) (code q b) (code q c)
      (q.label (outside a) (outside b)).val (q.label (outside a) (outside c)).val
      (q.label (outside b) (outside c)).val) i j=q.label (p i) (p j) := by
    apply Fin.ext
    change digit n (observerWord _ _ _ _ _ _ _ _) i j%5=_
    unfold observerWord
    rw [read_edge _ (fun z _=>small z.1 z.2) indices,observer_edge q given a b c lt (j.isLt.trans_le bound),
      Nat.mod_eq_of_lt (q.label _ _).isLt]
  rw [lab]
  exact congrArg (fun x : ℝ=>x^2) (q.measured _ _ (inj.ne (ne_of_lt lt)))
end Erdos132.SevenPinGeometry
#print axioms Erdos132.SevenPinGeometry.observer_realizes
