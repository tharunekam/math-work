prelude
import RamseyCoherenceUnit

namespace Erdos77HadamardSwitch

open Erdos77TripleEnergy (total total_congr)
open Erdos77WelchCells (phase)

/-- A finite symmetric sign table. Its diagonal is used only in the Gram
hypothesis. Every colored edge and degree below is loopless. -/
structure FinColoring (n : Nat) where
  entry : Fin n → Fin n → Bool
  symmetric : ∀i j, entry i j=entry j i

def FinColoring.switched {n : Nat} (A : FinColoring n) (f : Fin n → Bool) (i j : Fin n) : Bool :=
  (f i ^^ f j) ^^ A.entry i j

def FinColoring.edge {n : Nat} (A : FinColoring n) (f : Fin n → Bool) (c : Bool) (i j : Fin n) : Prop :=
  i≠j ∧ A.switched f i j=c

def FinColoring.degree {n : Nat} (A : FinColoring n) (f : Fin n → Bool) (c : Bool) (i : Fin n) : Int :=
  total n (fun j => if hj : j<n then (if i.val≠j ∧ A.switched f i ⟨j,hj⟩=c then 1 else 0) else 0)

def FinColoring.gram {n : Nat} (A : FinColoring n) (i j : Fin n) : Int :=
  total n (fun x => if hx : x<n then phase (A.entry ⟨x,hx⟩ i)*phase (A.entry ⟨x,hx⟩ j) else 0)

def FinColoring.balanced {n : Nat} (A : FinColoring n) (f : Fin n → Bool) (B : Int) : Prop :=
  ∀i, let d:=A.degree f false i-A.degree f true i; -B≤d ∧ d≤B

private def extension {n : Nat} (f : Fin n → Bool) (i : Nat) : Bool :=
  if h : i<n then f ⟨i,h⟩ else false

private def table {n : Nat} (A : FinColoring n) (i j : Nat) : Bool :=
  if h : i<n then extension (A.entry ⟨i,h⟩) j else false

def exceptionCount {n : Nat} (f g : Fin n → Bool) (e : Bool) : Int :=
  total n (fun x => if hx : x<n then (if (f ⟨x,hx⟩ ^^ g ⟨x,hx⟩)=e then 1 else 0) else 0)

private theorem count_at {n : Nat} (f g : Fin n → Bool) (e : Bool) :
    exceptionCount f g e=count n (fun x => extension f x ^^ extension g x) e := by
  apply total_congr; intro x hx
  simp [extension,hx]

private theorem degree_at {n : Nat} (A : FinColoring n) (f : Fin n → Bool) (c : Bool) (i : Fin n) :
    degree n n (table A) (extension f) c i.val=A.degree f c i := by
  apply total_congr; intro x hx
  simp [color,table,extension,FinColoring.switched,i.isLt,hx,Nat.ne_of_lt i.isLt,Nat.ne_of_lt hx]

private theorem balanced_at {n : Nat} (A : FinColoring n) (f : Fin n → Bool) {B : Int} (h : A.balanced f B) :
    Balanced n (table A) (extension f) B := by
  intro i hi
  have b:=h ⟨i,hi⟩
  dsimp only at b ⊢
  rw [←degree_at,←degree_at] at b
  exact b

private theorem gram_at {n : Nat} (A : FinColoring n) (i j : Fin n) : gram n (table A) i.val j.val=A.gram i j := by
  apply total_congr; intro x hx
  simp [table,extension,hx,i.isLt,j.isLt]

private theorem coherence_at {n : Nat} (A : FinColoring n) (D : Int)
    (h : ∀i j : Fin n, i≠j → -D≤A.gram i j ∧ A.gram i j≤D) :
    ∀x, x<n → ∀y, y<n → x≠y → -D≤gram n (table A) x y ∧ gram n (table A) x y≤D := by
  intro x hx y hy ne
  let i : Fin n:=⟨x,hx⟩
  let j : Fin n:=⟨y,hy⟩
  have g:=h i j (fun e => ne (congrArg Fin.val e))
  rw [←gram_at] at g
  exact g

private theorem edge_at {n : Nat} (A : FinColoring n) (f : Fin n → Bool) (c : Bool) (i j : Fin n) :
    Edge n n (table A) (extension f) c i.val j.val ↔ A.edge f c i j := by
  have v : i.val≠j.val ↔ i≠j := ⟨fun h e => h (congrArg Fin.val e),fun h e => h (Fin.eq_of_val_eq e)⟩
  simp [Edge,FinColoring.edge,FinColoring.switched,color,table,extension,i.isLt,j.isLt,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,v]

/-- A degree-balanced relative switch of a finite undirected coloring either
changes a bounded number of vertices or a positive fraction of all vertices. -/
theorem finite_switch_gap {n : Nat} (hn : 0<n) (A : FinColoring n) (f g : Fin n → Bool) (e : Bool) (B C D : Int)
    (B0 : 0≤B) (C0 : 0≤C) (D0 : 0≤D) (df : A.balanced f B) (dg : A.balanced g C)
    (coh : ∀i j : Fin n, i≠j → -D≤A.gram i j ∧ A.gram i j≤D) :
    2*exceptionCount f g e≤(B+C+2)*(B+C+2) ∨ (n:Int)<2*(D*exceptionCount f g e) := by
  rw [count_at]
  exact switch_distance_gap n hn (table A) (extension f) (extension g) e B C D B0 C0 D0
    (balanced_at A f df) (balanced_at A g dg) (coherence_at A D coh)

/-- With both actual degree discrepancies at most four, pair coherence one,
and more than 10,000 vertices, deleting at most 25 vertices makes all
remaining colored edges identical. -/
theorem finite_unit_degree_four {n : Nat} (wide : 10000<n) (A : FinColoring n) (f g : Fin n → Bool)
    (df : A.balanced f 4) (dg : A.balanced g 4)
    (coh : ∀i j : Fin n, i≠j → -1≤A.gram i j ∧ A.gram i j≤1) :
    ∃e : Bool, exceptionCount f g e≤25 ∧
      ∀i j : Fin n, (f i ^^ g i)≠e → (f j ^^ g j)≠e → ∀c, (A.edge f c i j ↔ A.edge g c i j) := by
  obtain ⟨e,b,same⟩:=large_unit_agreement n (by omega) (table A) (extension f) (extension g) 4 4
    (by decide) (by decide) (balanced_at A f df) (balanced_at A g dg) (coherence_at A 1 coh) (by omega)
  refine ⟨e,?_,?_⟩
  · rw [count_at]; omega
  · intro i j hi hj c
    have h:=same i.val j.val (by simpa [extension,i.isLt] using hi) (by simpa [extension,j.isLt] using hj) c
    simpa only [edge_at] using h

end Erdos77HadamardSwitch

#print axioms Erdos77HadamardSwitch.finite_switch_gap
#print axioms Erdos77HadamardSwitch.finite_unit_degree_four
