import Init.Data.List.FinRange

namespace Erdos132.EvenDiameterTwelve

abbrev Site := Fin 12
abbrev Chord := Fin 66

def ends (i : Chord) : Site × Site :=
  (#[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11)] : Array (Site × Site))[i.val]!

def incident (v : Site) (i : Chord) : Bool := (ends i).1==v || (ends i).2==v

def meet (i j : Chord) : Bool :=
  let (a,b):=ends i
  let (c,d):=ends j
  a==c || a==d || b==c || b==d ||
    (decide (a<c ∧ c<b) != decide (a<d ∧ d<b))

def inside (s : Nat) (i : Chord) : Bool :=
  s.testBit (ends i).1.val && s.testBit (ends i).2.val

def weight (s : Nat) : Nat :=
  (List.finRange 12).countP (fun i=>s.testBit i.val)

/-- A chord set on twelve cyclically enumerated points, meeting every site
and every seven-element subset, in which disjoint chords cross. -/
structure Admissible (G : Chord → Prop) : Prop where
  covers : ∀v,∃e,G e ∧ incident v e=true
  half : ∀s,weight s=7 → ∃e,G e ∧ inside s e=true
  cross : ∀i j,G i → G j → meet i j=true

inductive Tree
  | vertex (v : Site)
  | half (s : Nat)
  | branch (e : Chord) (absent present : Tree)
deriving Inhabited

def Tree.check (t : Tree) (B : Chord → Bool) : Bool :=
  match t with
  | .vertex v=>(List.finRange 66).all (fun i=>!B i || !incident v i)
  | .half s=>decide (weight s=7) && (List.finRange 66).all (fun i=>!B i || !inside s i)
  | .branch e no yes=>no.check (fun j=>B j && (decide (j ≠ e))) && yes.check (fun j=>B j && meet e j)

theorem Tree.sound {G : Chord → Prop} (valid : Admissible G) (t : Tree)
    (B : Chord → Bool) (sub : ∀i,G i → B i=true) (ok : t.check B=true) : False := by
  induction t generalizing B with
  | vertex v =>
    obtain ⟨i,used,touch⟩:=valid.covers v
    have rejected:=List.all_eq_true.mp ok i (by simp)
    simp [sub i used,touch] at rejected
  | half s =>
    obtain ⟨enough,all⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨i,used,hit⟩:=valid.half s (of_decide_eq_true enough)
    have rejected:=List.all_eq_true.mp all i (by simp)
    simp [sub i used,hit] at rejected
  | branch e no yes noSound yesSound =>
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp ok
    by_cases used : G e
    · apply yesSound (fun j=>B j && meet e j) ?_ right
      intro j hj
      simp [sub j hj,valid.cross e j used hj]
    · apply noSound (fun j=>B j && (decide (j ≠ e))) ?_ left
      intro j hj
      have ne : j≠e := fun eq=>used (eq ▸ hj)
      simp [sub j hj,ne]

def opposite (i : Fin 6) : Chord :=
  (#[5,16,26,35,43,50] : Array Chord)[i.val]!

theorem opposite_ends : ∀i : Fin 6,(ends (opposite i)).1.val=i.val ∧
    (ends (opposite i)).2.val=i.val+6 := by decide

private def cut0 : Tree :=
  (.branch 0 (.branch 10 (.branch 11 (.branch 21 (.branch 30 (.branch 38 (.branch 45 (.branch 51 (.branch 56 (.branch 60 (.branch 63 (.branch 65 (.branch 1 (.branch 9 (.branch 20 (.branch 12 (.branch 22 (.branch 31 (.branch 39 (.branch 46 (.branch 52 (.branch 57 (.branch 61 (.branch 64 (.branch 2 (.branch 8 (.branch 19 (.branch 29 (.branch 13 (.branch 23 (.branch 32 (.branch 40 (.branch 3 (.branch 37 (.branch 14 (.branch 24 (.branch 28 (.branch 47 (.branch 4 (.branch 33 (.branch 15 (.half 127) (.vertex 0)) (.half 3847)) (.branch 18 (.branch 7 (.branch 27 (.branch 36 (.branch 17 (.branch 44 (.branch 6 (.half 4033) (.vertex 6)) (.branch 6 (.half 4033) (.vertex 6))) (.branch 44 (.branch 6 (.half 2269) (.vertex 6)) (.branch 6 (.half 3277) (.vertex 6)))) (.branch 17 (.branch 6 (.half 4033) (.vertex 6)) (.branch 6 (.half 3781) (.vertex 6)))) (.branch 48 (.branch 6 (.half 4033) (.vertex 6)) (.half 3103))) (.vertex 6)) (.half 508))) (.half 1567)) (.half 1016)) (.half 3971)) (.half 4033)) (.half 2032)) (.half 4064)) (.half 1807)) (.half 1927)) (.half 1987)) (.half 2017)) (.half 1016)) (.half 508)) (.half 254)) (.half 2032)) (.half 127)) (.half 127)) (.half 127)) (.half 575)) (.half 799)) (.half 911)) (.half 967)) (.half 995)) (.half 1009)) (.half 508)) (.half 254)) (.half 1016)) (.half 127)) (.half 127)) (.half 127)) (.half 127)) (.half 319)) (.half 415)) (.half 463)) (.half 487)) (.half 499)) (.half 505)) (.half 254)) (.half 508))

private def cut1 : Tree :=
  (.branch 0 (.branch 11 (.branch 10 (.branch 21 (.branch 30 (.branch 38 (.branch 45 (.branch 51 (.branch 56 (.branch 60 (.branch 63 (.branch 65 (.branch 1 (.branch 12 (.branch 20 (.branch 9 (.branch 22 (.branch 31 (.branch 39 (.branch 46 (.branch 52 (.branch 57 (.branch 61 (.branch 64 (.branch 2 (.branch 13 (.branch 19 (.branch 29 (.branch 8 (.branch 23 (.branch 32 (.branch 40 (.branch 3 (.branch 14 (.branch 37 (.branch 28 (.branch 18 (.branch 58 (.branch 62 (.branch 47 (.branch 53 (.branch 7 (.branch 59 (.branch 17 (.branch 27 (.branch 36 (.branch 44 (.branch 4 (.branch 6 (.half 3971) (.vertex 1)) (.branch 6 (.half 3971) (.vertex 1))) (.branch 6 (.half 3971) (.vertex 1))) (.branch 54 (.branch 6 (.half 3971) (.vertex 1)) (.half 2111))) (.branch 44 (.branch 4 (.branch 6 (.half 443) (.vertex 1)) (.branch 6 (.half 2459) (.vertex 1))) (.branch 6 (.half 3971) (.vertex 1)))) (.branch 36 (.branch 44 (.branch 4 (.branch 27 (.branch 6 (.vertex 7) (.half 254)) (.branch 6 (.vertex 7) (.half 254))) (.branch 27 (.branch 6 (.vertex 7) (.half 254)) (.branch 6 (.vertex 7) (.half 254)))) (.branch 27 (.branch 4 (.branch 6 (.vertex 7) (.half 254)) (.branch 6 (.vertex 7) (.half 254))) (.branch 4 (.branch 6 (.vertex 7) (.half 254)) (.branch 6 (.vertex 7) (.half 254))))) (.branch 54 (.branch 4 (.branch 6 (.vertex 7) (.half 254)) (.branch 6 (.vertex 7) (.half 254))) (.half 2111)))) (.half 127)) (.half 254)) (.half 1087)) (.half 1567)) (.half 127)) (.half 127)) (.half 508)) (.half 1016)) (.half 2032)) (.half 4033)) (.half 4064)) (.half 1807)) (.half 1927)) (.half 1987)) (.half 254)) (.half 1016)) (.half 508)) (.half 2017)) (.half 2032)) (.half 127)) (.half 127)) (.half 127)) (.half 575)) (.half 799)) (.half 911)) (.half 967)) (.half 995)) (.half 254)) (.half 508)) (.half 1009)) (.half 1016)) (.half 127)) (.half 127)) (.half 127)) (.half 127)) (.half 319)) (.half 415)) (.half 463)) (.half 487)) (.half 499)) (.half 254)) (.half 505)) (.half 508))

private def cut2 : Tree :=
  (.branch 11 (.branch 21 (.branch 0 (.branch 10 (.branch 30 (.branch 38 (.branch 45 (.branch 51 (.branch 56 (.branch 60 (.branch 63 (.branch 65 (.branch 1 (.branch 12 (.branch 22 (.branch 20 (.branch 9 (.branch 31 (.branch 39 (.branch 46 (.branch 52 (.branch 57 (.branch 61 (.branch 64 (.branch 2 (.branch 13 (.branch 23 (.branch 29 (.branch 19 (.branch 8 (.branch 62 (.branch 58 (.branch 28 (.branch 37 (.branch 3 (.branch 7 (.branch 18 (.branch 53 (.branch 27 (.branch 59 (.branch 17 (.half 3847) (.vertex 2)) (.half 127)) (.branch 14 (.branch 24 (.branch 4 (.branch 44 (.branch 15 (.branch 36 (.branch 5 (.half 127) (.branch 17 (.vertex 8) (.half 508))) (.branch 5 (.half 127) (.branch 17 (.vertex 8) (.half 508)))) (.branch 36 (.branch 17 (.vertex 8) (.half 445)) (.branch 17 (.vertex 8) (.half 445)))) (.branch 15 (.branch 5 (.half 127) (.branch 17 (.vertex 8) (.half 508))) (.branch 17 (.vertex 8) (.half 445)))) (.branch 48 (.branch 6 (.branch 17 (.vertex 8) (.half 508)) (.branch 17 (.vertex 8) (.half 508))) (.half 3103))) (.vertex 8)) (.half 4033))) (.half 1087)) (.half 508)) (.half 254)) (.half 4064)) (.half 2032)) (.half 1016)) (.half 127)) (.half 127)) (.half 254)) (.half 508)) (.half 1016)) (.half 1987)) (.half 2017)) (.half 2032)) (.half 127)) (.half 127)) (.half 127)) (.half 575)) (.half 799)) (.half 911)) (.half 967)) (.half 254)) (.half 508)) (.half 995)) (.half 1009)) (.half 1016)) (.half 127)) (.half 127)) (.half 127)) (.half 127)) (.half 319)) (.half 415)) (.half 463)) (.half 487)) (.half 254)) (.half 508)) (.half 499)) (.half 505))

private def cut3 : Tree :=
  (.branch 21 (.branch 30 (.branch 11 (.branch 0 (.branch 10 (.branch 38 (.branch 45 (.branch 51 (.branch 56 (.branch 60 (.branch 63 (.branch 65 (.branch 12 (.branch 22 (.branch 31 (.branch 1 (.branch 20 (.branch 9 (.branch 64 (.branch 61 (.branch 57 (.branch 39 (.branch 46 (.branch 52 (.branch 2 (.branch 8 (.branch 13 (.branch 19 (.branch 29 (.branch 23 (.branch 32 (.branch 62 (.branch 37 (.branch 3 (.branch 14 (.branch 18 (.branch 28 (.branch 58 (.branch 7 (.branch 36 (.branch 27 (.half 3599) (.vertex 3)) (.branch 24 (.branch 4 (.branch 33 (.branch 15 (.branch 44 (.branch 5 (.half 127) (.branch 17 (.branch 27 (.vertex 9) (.half 827)) (.branch 27 (.vertex 9) (.half 1016)))) (.branch 5 (.half 127) (.branch 17 (.branch 27 (.vertex 9) (.half 827)) (.branch 27 (.vertex 9) (.half 1016))))) (.branch 44 (.branch 17 (.branch 27 (.vertex 9) (.half 827)) (.branch 27 (.vertex 9) (.half 953))) (.branch 17 (.branch 27 (.vertex 9) (.half 827)) (.branch 27 (.vertex 9) (.half 953))))) (.vertex 9)) (.branch 33 (.branch 6 (.branch 17 (.branch 27 (.vertex 9) (.half 1016)) (.branch 27 (.vertex 9) (.half 1016))) (.branch 17 (.branch 27 (.vertex 9) (.half 890)) (.branch 27 (.vertex 9) (.half 1016)))) (.vertex 9))) (.half 3971))) (.half 254)) (.half 127)) (.half 1016)) (.half 508)) (.half 4033)) (.half 4064)) (.half 2032)) (.half 127)) (.half 1927)) (.half 1987)) (.half 1016)) (.half 508)) (.half 2017)) (.half 254)) (.half 2032)) (.half 575)) (.half 799)) (.half 911)) (.half 127)) (.half 127)) (.half 127)) (.half 254)) (.half 508)) (.half 1016)) (.half 967)) (.half 995)) (.half 1009)) (.half 127)) (.half 127)) (.half 127)) (.half 127)) (.half 319)) (.half 415)) (.half 463)) (.half 254)) (.half 508)) (.half 505)) (.half 487)) (.half 499))

private def cut4 : Tree :=
  (.branch 30 (.branch 38 (.branch 21 (.branch 11 (.branch 0 (.branch 10 (.branch 65 (.branch 63 (.branch 45 (.branch 51 (.branch 56 (.branch 60 (.branch 9 (.branch 61 (.branch 64 (.branch 20 (.branch 1 (.branch 12 (.branch 22 (.branch 31 (.branch 39 (.branch 46 (.branch 52 (.branch 57 (.branch 8 (.branch 19 (.branch 58 (.branch 62 (.branch 29 (.branch 2 (.branch 13 (.branch 23 (.branch 28 (.branch 18 (.branch 3 (.branch 7 (.branch 37 (.branch 32 (.branch 14 (.branch 36 (.branch 27 (.branch 44 (.half 3103) (.vertex 10)) (.branch 4 (.branch 24 (.branch 44 (.half 3103) (.vertex 10)) (.half 443)) (.branch 24 (.branch 44 (.half 3103) (.vertex 10)) (.half 1435)))) (.branch 24 (.branch 4 (.branch 33 (.branch 15 (.branch 44 (.vertex 4) (.half 2032)) (.branch 44 (.vertex 4) (.half 1969))) (.half 823)) (.branch 33 (.branch 6 (.branch 17 (.branch 27 (.branch 44 (.vertex 4) (.half 2032)) (.branch 44 (.vertex 4) (.half 2032))) (.branch 27 (.branch 44 (.vertex 4) (.half 1780)) (.branch 44 (.vertex 4) (.half 2032)))) (.branch 17 (.branch 27 (.branch 44 (.vertex 4) (.half 1654)) (.branch 44 (.vertex 4) (.half 1906))) (.branch 27 (.branch 44 (.vertex 4) (.half 1654)) (.branch 44 (.vertex 4) (.half 2032))))) (.half 1815))) (.half 1939))) (.half 4033)) (.half 1927)) (.half 2032)) (.half 254)) (.half 4064)) (.half 508)) (.half 1016)) (.half 1987)) (.half 2017)) (.half 2032)) (.half 1016)) (.half 127)) (.half 127)) (.half 508)) (.half 254)) (.half 127)) (.half 575)) (.half 799)) (.half 911)) (.half 967)) (.half 995)) (.half 1009)) (.half 1016)) (.half 508)) (.half 127)) (.half 127)) (.half 254)) (.half 127)) (.half 127)) (.half 319)) (.half 415)) (.half 127)) (.half 127)) (.half 254)) (.half 508)) (.half 505)) (.half 499)) (.half 463)) (.half 487))

private def cut5 : Tree :=
  (.branch 10 (.branch 65 (.branch 0 (.branch 11 (.branch 21 (.branch 30 (.branch 38 (.branch 45 (.branch 51 (.branch 56 (.branch 60 (.branch 63 (.branch 9 (.branch 20 (.branch 64 (.branch 1 (.branch 12 (.branch 22 (.branch 31 (.branch 39 (.branch 46 (.branch 52 (.branch 57 (.branch 61 (.branch 8 (.branch 19 (.branch 29 (.branch 62 (.branch 2 (.branch 13 (.branch 23 (.branch 32 (.branch 37 (.branch 28 (.branch 3 (.branch 14 (.branch 18 (.branch 40 (.branch 24 (.branch 44 (.branch 4 (.half 2111) (.vertex 11)) (.branch 7 (.branch 27 (.branch 59 (.branch 17 (.branch 36 (.branch 4 (.vertex 5) (.half 4064)) (.branch 4 (.vertex 5) (.half 4064))) (.branch 36 (.branch 4 (.vertex 5) (.half 3308)) (.branch 4 (.vertex 5) (.half 3812)))) (.vertex 5)) (.branch 59 (.branch 4 (.vertex 5) (.half 4064)) (.vertex 5))) (.half 254))) (.half 3971)) (.half 1807)) (.half 508)) (.half 4033)) (.half 4064)) (.half 1016)) (.half 2032)) (.half 1927)) (.half 1987)) (.half 2017)) (.half 2032)) (.half 127)) (.half 1016)) (.half 508)) (.half 254)) (.half 127)) (.half 127)) (.half 575)) (.half 799)) (.half 911)) (.half 967)) (.half 995)) (.half 1009)) (.half 1016)) (.half 127)) (.half 508)) (.half 254)) (.half 127)) (.half 127)) (.half 127)) (.half 319)) (.half 415)) (.half 463)) (.half 487)) (.half 499)) (.half 505)) (.half 508)) (.half 127)) (.half 254))

private def cut (i : Fin 6) : Tree := (#[cut0,cut1,cut2,cut3,cut4,cut5] : Array Tree)[i.val]!

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem all_checked : ∀i : Fin 6,(cut i).check (fun j=>decide (j ≠ opposite i))=true := by decide

/-- The six opposite chords all belong to an intersecting chord family if
every site has an edge and every seven-site subset has an internal edge. -/
theorem all_opposite {G : Chord → Prop} (valid : Admissible G) (i : Fin 6) : G (opposite i) := by
  classical
  apply Classical.byContradiction
  intro missing
  apply Tree.sound valid (cut i) (fun j=>decide (j ≠ opposite i)) ?_ (all_checked i)
  intro j hj
  have ne : j≠opposite i := fun eq=>missing (eq ▸ hj)
  simp [ne]

end Erdos132.EvenDiameterTwelve
#print axioms Erdos132.EvenDiameterTwelve.opposite_ends
#print axioms Erdos132.EvenDiameterTwelve.all_opposite
