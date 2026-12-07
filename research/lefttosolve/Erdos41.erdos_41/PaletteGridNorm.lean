module
prelude
public import PaletteProductTest
public import Init.Data.List.Nat.Sum

@[expose] public section
namespace Erdos41.PaletteGridNorm
open PaletteProductTest

def moment : List Nat → Nat
  | [] => 0
  | z::zs => z*z+moment zs

def tensor (x y : List Nat) : List Nat :=
  x.foldr (fun a zs => (y.map (fun b => a*b))++zs) []

private theorem appended (xs ys : List Nat) : moment (xs++ys) = moment xs+moment ys := by
  induction xs with
  | nil => simp [moment]
  | cons x xs ih => simp [moment,ih,Nat.add_assoc]

private theorem scaled (a : Nat) (xs : List Nat) :
    moment (xs.map (fun x => a*x)) = (a*a)*moment xs := by
  induction xs with
  | nil => simp [moment]
  | cons x xs ih =>
    simp only [List.map_cons,moment,ih,Nat.mul_add,Nat.mul_comm,
      Nat.mul_left_comm,Nat.mul_assoc]

theorem tensor_moment (x y : List Nat) : moment (tensor x y) = moment x*moment y := by
  induction x with
  | nil => simp [tensor,moment]
  | cons a xs ih =>
    change moment (y.map (fun b => a*b)++tensor xs y)=_
    rw [appended,scaled,ih]
    simp only [moment,Nat.add_mul]

def weights (c : Axis α) : List Nat := (c.a+c.b)::List.replicate (c.a+c.b) c.a

private theorem repeated (n a : Nat) : moment (List.replicate n a) = n*(a*a) := by
  induction n with
  | zero => simp [moment]
  | succ n ih => simp [List.replicate_succ,moment,ih,Nat.succ_mul,Nat.add_comm]

theorem coord (c : Axis α) : moment (weights c)=(c.a+c.b)*c.factor := by
  simp only [weights,moment,repeated,coordinate_norm]

def table : List (Axis α) → List Nat
  | [] => [1]
  | c::cs => tensor (weights c) (table cs)

def nonzeroBins : List (Axis α) → Nat
  | [] => 1
  | c::cs => (c.a+c.b)*nonzeroBins cs

theorem table_norm (cs : List (Axis α)) :
    moment (table cs)=nonzeroBins cs*factors cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [table,tensor_moment,coord,ih,nonzeroBins,factors,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem moment_map {β : Type} (zs : List β) (f : β → Nat) :
    moment (zs.map f)=(zs.map (fun z => (f z)^2)).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [moment,ih,Nat.pow_two]

end Erdos41.PaletteGridNorm
#print axioms Erdos41.PaletteGridNorm.tensor_moment
#print axioms Erdos41.PaletteGridNorm.table_norm
