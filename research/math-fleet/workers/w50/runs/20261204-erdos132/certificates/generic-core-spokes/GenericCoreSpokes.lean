import Init

namespace Erdos132.GenericCoreSpokes

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def pt : Nat → Int × Int
  | 0 => (11, 21)
  | 1 => (38, 62)
  | 2 => (86, 101)
  | 3 => (134, 179)
  | 4 => (229, 281)
  | 5 => (331, 419)
  | 6 => (499, 587)
  | 7 => (701, 797)
  | 8 => (919, 1013)
  | _ => (0,0)

def ds (i j : Nat) : Int :=
  let p := pt i
  let q := pt j
  (p.1-q.1)^2+(p.2-q.2)^2

def labels : List Int := [2410, 12025, 3825, 40093, 22905, 8388, 115124, 84442, 52849, 19429, 260804, 213298, 161149, 96409, 29448, 558500, 488146, 406765, 299689, 166536, 56448, 1078276, 979794, 862641, 703413, 489040, 279784, 84904, 1808528, 1680562, 1525633, 1311781, 1011924, 698580, 357876, 94180]

theorem labels_exact :
    (List.range 9).flatMap (fun i => (List.range i).map (ds i)) = labels := by
  decide +kernel

def legal (u v w : Int) : Bool :=
  (List.range 9).any (fun i => (3≤i) && (ds 0 i == u) && (ds 1 i == v) && (ds 2 i == w))

def gram (u v w : Int) : Int :=
  let a := ds 0 1
  let b := ds 0 2
  let c := a+b-ds 1 2
  let X := u+a-v
  let Y := u+b-w
  u*(4*a*b-c^2) - (b*X^2-c*X*Y+a*Y^2)

def row (u : Int) : Bool :=
  labels.all (fun v => labels.all (fun w => (gram u v w != 0) || legal u v w))

private theorem row_0 : row 2410 = true := by decide +kernel
private theorem row_1 : row 12025 = true := by decide +kernel
private theorem row_2 : row 3825 = true := by decide +kernel
private theorem row_3 : row 40093 = true := by decide +kernel
private theorem row_4 : row 22905 = true := by decide +kernel
private theorem row_5 : row 8388 = true := by decide +kernel
private theorem row_6 : row 115124 = true := by decide +kernel
private theorem row_7 : row 84442 = true := by decide +kernel
private theorem row_8 : row 52849 = true := by decide +kernel
private theorem row_9 : row 19429 = true := by decide +kernel
private theorem row_10 : row 260804 = true := by decide +kernel
private theorem row_11 : row 213298 = true := by decide +kernel
private theorem row_12 : row 161149 = true := by decide +kernel
private theorem row_13 : row 96409 = true := by decide +kernel
private theorem row_14 : row 29448 = true := by decide +kernel
private theorem row_15 : row 558500 = true := by decide +kernel
private theorem row_16 : row 488146 = true := by decide +kernel
private theorem row_17 : row 406765 = true := by decide +kernel
private theorem row_18 : row 299689 = true := by decide +kernel
private theorem row_19 : row 166536 = true := by decide +kernel
private theorem row_20 : row 56448 = true := by decide +kernel
private theorem row_21 : row 1078276 = true := by decide +kernel
private theorem row_22 : row 979794 = true := by decide +kernel
private theorem row_23 : row 862641 = true := by decide +kernel
private theorem row_24 : row 703413 = true := by decide +kernel
private theorem row_25 : row 489040 = true := by decide +kernel
private theorem row_26 : row 279784 = true := by decide +kernel
private theorem row_27 : row 84904 = true := by decide +kernel
private theorem row_28 : row 1808528 = true := by decide +kernel
private theorem row_29 : row 1680562 = true := by decide +kernel
private theorem row_30 : row 1525633 = true := by decide +kernel
private theorem row_31 : row 1311781 = true := by decide +kernel
private theorem row_32 : row 1011924 = true := by decide +kernel
private theorem row_33 : row 698580 = true := by decide +kernel
private theorem row_34 : row 357876 = true := by decide +kernel
private theorem row_35 : row 94180 = true := by decide +kernel

theorem three_old : labels.all row = true := by
  simp only [labels,List.all_cons,List.all_nil,row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18, row_19, row_20, row_21, row_22, row_23, row_24, row_25, row_26, row_27, row_28, row_29, row_30, row_31, row_32, row_33, row_34, row_35,Bool.true_and]

abbrev Triple := Int × Int × Int

def lnorm (i : Nat) : Int := (pt i).1^2+(pt i).2^2

def line (i j : Nat) (difference : Int) : Triple :=
  (2*((pt j).1-(pt i).1),2*((pt j).2-(pt i).2),lnorm j-lnorm i+difference)

def intersect (L M : Triple) : Triple :=
  (L.2.2*M.2.1-L.2.1*M.2.2,L.1*M.2.2-L.2.2*M.1,L.1*M.2.1-L.2.1*M.1)

def measure (P : Triple) (i : Nat) : Int :=
  (P.1-P.2.2*(pt i).1)^2+(P.2.1-P.2.2*(pt i).2)^2

def twoOld (u v : Int) : Bool :=
  let P := intersect (line 0 1 (u-v)) (line 2 3 0)
  (P.2.2 != 0) && (measure P 0 != u*P.2.2^2)

def oneOld (a b : Nat) : Bool :=
  let P := intersect (line 1 2 0) (line a b 0)
  (P.2.2 != 0) && labels.all (fun u => measure P 0 != u*P.2.2^2)

def noOld (a b c d e f : Nat) : Bool :=
  let P := intersect (line a b 0) (line c d 0)
  (P.2.2 != 0) && (measure P e != measure P f)

theorem two_old_one_collision :
    labels.all (fun u => labels.all (twoOld u)) = true := by decide +kernel

theorem one_old_two_collisions : (oneOld 1 3 && oneOld 3 4) = true := by decide +kernel

theorem three_forest_collisions :
    (noOld 0 1 0 2 0 3 && noOld 0 1 0 2 3 4 && noOld 0 1 2 3 4 5) = true := by
  decide +kernel

abbrev Edge := Fin 9 × Fin 9

/-- Equality of the two unordered endpoint pairs. -/
def sameEdge (e f : Edge) : Prop :=
  (e.1=f.1 ∧ e.2=f.2) ∨ (e.1=f.2 ∧ e.2=f.1)

private theorem present_all : ∀ i j : Fin 9, i≠j → ds i.val j.val∈labels := by
  decide +kernel

private theorem separates_all : ∀ i j k l : Fin 9, i≠j → k≠l →
    ds i.val j.val=ds k.val l.val → sameEdge (i,j) (k,l) := by
  unfold sameEdge
  decide +kernel

def measured (e : Edge) : Int := ds e.1.val e.2.val

theorem recognized {e f g : Edge} (he : e.1≠e.2) (hf : f.1≠f.2) (hg : g.1≠g.2)
    (vanish : gram (measured e) (measured f) (measured g)=0) :
    ∃ i : Fin 9, sameEdge e (0,i) ∧ sameEdge f (1,i) ∧ sameEdge g (2,i) := by
  have u := List.all_eq_true.mp three_old _ (present_all _ _ he)
  have v := List.all_eq_true.mp u _ (present_all _ _ hf)
  have w := List.all_eq_true.mp v _ (present_all _ _ hg)
  change (gram (measured e) (measured f) (measured g) != 0 ||
      legal (measured e) (measured f) (measured g))=true at w
  have witness : legal (measured e) (measured f) (measured g)=true := by simpa [vanish] using w
  obtain ⟨j,hj,values⟩ := List.any_eq_true.mp witness
  have j9 : j<9 := List.mem_range.mp hj
  have hval : 3≤j ∧ ds 0 j=measured e ∧ ds 1 j=measured f ∧ ds 2 j=measured g := by
    simpa [Bool.and_eq_true,and_assoc] using values
  have least : 3≤j := hval.1
  let i : Fin 9 := ⟨j,j9⟩
  have away (k : Fin 9) (hk : k.val<3) : k≠i := by
    intro E
    have H := congrArg Fin.val E
    change k.val=j at H
    omega
  exact ⟨i,separates_all _ _ 0 i he (away 0 (by decide)) hval.2.1.symm,
    separates_all _ _ 1 i hf (away 1 (by decide)) hval.2.2.1.symm,
    separates_all _ _ 2 i hg (away 2 (by decide)) hval.2.2.2.symm⟩

end Erdos132.GenericCoreSpokes

#print axioms Erdos132.GenericCoreSpokes.labels_exact
#print axioms Erdos132.GenericCoreSpokes.three_old
#print axioms Erdos132.GenericCoreSpokes.two_old_one_collision
#print axioms Erdos132.GenericCoreSpokes.one_old_two_collisions
#print axioms Erdos132.GenericCoreSpokes.three_forest_collisions

#print axioms Erdos132.GenericCoreSpokes.recognized
