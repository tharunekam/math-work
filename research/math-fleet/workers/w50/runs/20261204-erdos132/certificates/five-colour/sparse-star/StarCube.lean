module
prelude
public import StarQuota
public section

namespace Erdos132.StarCube
open Erdos132.StarDecision Erdos132.StarQuota

@[expose] def seedN (t : Fin 20) : Nat := #[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,6][t.val]!
@[expose] def seedWord (t : Fin 20) : Nat := #[435792,653904,612752,629136,1042832,365200,978324,966036,1031572,753300,1015396,1031076,753572,981476,513764,780004,687844,749540,1002739008,1018536036][t.val]!
@[expose] def pos (n i j : Nat) : Nat := i*(2*n-i-1)/2 + (j-i-1)
@[expose] def smallEdge (n w i j : Nat) : Fin 4 := ⟨(w/4^(pos n (min i j) (max i j)))%4,by omega⟩
@[expose] def oldEdge (root i j : Nat) : Fin 5 :=
  let c := smallEdge 8 root i j
  ⟨c.val,by omega⟩

/-- On an edge incident to the ninth site, only an expressly fixed coordinate
may be used. The eight old sites are the packed four-colour root. -/
@[expose] def partialEdge (root : Nat) (cells : List Cell) (i j : Fin 9) : Option (Fin 5) :=
  if a : i.val < 8 then
    if b : j.val < 8 then some (oldEdge root i j) else lookup cells ⟨i.val,a⟩
  else if b : j.val < 8 then lookup cells ⟨j.val,b⟩ else some 0

@[expose] def fullEdge (root : Nat) (r : Row) (i j : Fin 9) : Fin 5 :=
  if a : i.val < 8 then
    if b : j.val < 8 then oldEdge root i j else r ⟨i.val,a⟩
  else if b : j.val < 8 then r ⟨j.val,b⟩ else 0

theorem fixed_sound {root : Nat} {cells : List Cell} {r : Row} (agree : Matches cells r)
    {i j : Fin 9} {c : Fin 5} (known : partialEdge root cells i j = some c) :
    fullEdge root r i j = c := by
  by_cases a : i.val < 8 <;> by_cases b : j.val < 8
  · simpa [partialEdge,fullEdge,a,b] using known
  · simp only [partialEdge,dif_pos a,dif_neg b] at known
    simpa only [fullEdge,dif_pos a,dif_neg b] using (lookup_agrees agree known)
  · simp only [partialEdge,dif_neg a,dif_pos b] at known
    simpa only [fullEdge,dif_neg a,dif_pos b] using (lookup_agrees agree known)
  · simpa [partialEdge,fullEdge,a,b] using known

@[expose] def site (word : Nat) {n : Nat} (i : Fin n) : Fin 9 :=
  ⟨(word/16^i.val%16)%9,by omega⟩
@[expose] def col (word : Nat) (i : Fin 4) : Fin 5 :=
  ⟨(word/8^i.val%8)%5,by omega⟩

@[expose] def Same (a b : Option (Fin 5)) : Prop := a.isSome=true ∧ a=b

instance (a b : Option (Fin 5)) : Decidable (Same a b) := by
  unfold Same
  infer_instance

@[expose] def Circle (root : Nat) (cells : List Cell) (w : Nat) : Prop :=
  let v := fun i : Fin 5 => site w i
  let E := fun i j : Fin 5 => partialEdge root cells (v i) (v j)
  (∀ i j, v i=v j → i=j) ∧ Same (E 0 2) (E 0 3) ∧ Same (E 0 2) (E 0 4) ∧
    Same (E 1 2) (E 1 3) ∧ Same (E 1 2) (E 1 4)

@[expose] def Occurs (root : Nat) (cells : List Cell) (t : Fin 20) (v p : Nat) : Prop :=
  (∀ i j : Fin (seedN t), site v i=site v j → i=j) ∧
  (∀ c d : Fin 4, col p c=col p d → c=d) ∧
  ∀ i j : Fin (seedN t), i≠j →
    partialEdge root cells (site v i) (site v j) =
      some (col p (smallEdge (seedN t) (seedWord t) i j))

inductive Evidence where
  | circle (sites : Nat)
  | obstruction (seed : Fin 20) (sites palette : Nat)
  deriving Inhabited

@[expose] def Valid (root : Nat) (cells : List Cell) : Evidence → Prop
  | .circle sites => Circle root cells sites
  | .obstruction t sites p => Occurs root cells t sites p

instance (root : Nat) (cells : List Cell) (e : Evidence) : Decidable (Valid root cells e) := by
  cases e <;> unfold Valid
  · unfold Circle
    infer_instance
  · unfold Occurs
    infer_instance

end Erdos132.StarCube
#print axioms Erdos132.StarCube.fixed_sound
