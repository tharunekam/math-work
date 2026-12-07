module
prelude
public import PaletteGridNorm
public import Init.Data.List.Range

@[expose] public section
namespace Erdos41.PaletteTableIndex
open PaletteProductTest PaletteGridNorm

def size : List (Axis α) → Nat
  | [] => 1
  | c::cs => (c.a+c.b+1)*size cs

private theorem tensor_length (x y : List Nat) : (tensor x y).length = x.length*y.length := by
  induction x with
  | nil => simp [tensor]
  | cons a xs ih =>
    change ((y.map (fun b => a*b))++tensor xs y).length = _
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem table_length (cs : List (Axis α)) : (table cs).length=size cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [table,size,tensor_length,weights,ih]

theorem tensor_pick (xs ys : List Nat) {i j a b : Nat}
    (first : xs[i]?=some a) (second : ys[j]?=some b) :
    (tensor xs ys)[i*ys.length+j]? = some (a*b) := by
  obtain ⟨bound,_⟩ := List.getElem_of_getElem? second
  induction xs generalizing i with
  | nil => simp at first
  | cons x xs ih =>
    change ((ys.map (fun b => x*b))++tensor xs ys)[i*ys.length+j]?=_
    cases i with
    | zero =>
      have xa : x=a := by simpa using first
      subst a
      simp only [Nat.zero_mul,Nat.zero_add]
      rw [List.getElem?_append_left (by simpa only [List.length_map] using bound),
        List.getElem?_map,second]
      rfl
    | succ i =>
      have tail : xs[i]?=some a := by simpa using first
      have step : (ys.map (fun b => x*b)).length ≤ (i+1)*ys.length+j := by
        simp only [List.length_map,Nat.succ_mul]
        omega
      rw [List.getElem?_append_right step]
      have off : (i+1)*ys.length+j-(ys.map (fun b => x*b)).length=i*ys.length+j := by
        simp only [List.length_map,Nat.succ_mul]
        omega
      rw [off]
      exact ih tail

theorem axis_pick (c : Axis α) (d : Nat) (hd : d<c.a+c.b+1) :
    (weights c)[d]?=some (if d=0 then c.a+c.b else c.a) := by
  cases d with
  | zero => rfl
  | succ k =>
    change (List.replicate (c.a+c.b) c.a)[k]?=some c.a
    exact List.getElem?_replicate_of_lt (by omega)

def read (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

theorem enumerate (xs : List Nat) : (List.range xs.length).map (read xs)=xs := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [List.getElem_map,read,List.getElem?_eq_getElem hi]

end Erdos41.PaletteTableIndex
#print axioms Erdos41.PaletteTableIndex.tensor_pick
#print axioms Erdos41.PaletteTableIndex.enumerate
