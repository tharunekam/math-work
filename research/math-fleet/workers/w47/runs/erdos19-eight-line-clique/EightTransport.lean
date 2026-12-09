import E19Canonical
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

namespace Erdos19.EightTransport

def pack : List Nat → Nat
  | [] => 0
  | x::xs => x+256*pack xs

def digits : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,a => a%256 :: digits n (a/256)

theorem recover (xs : List Nat) (bounded : ∀ x∈xs,x<256) :
    digits xs.length (pack xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := bounded x (by simp)
    have hr : (x+256*pack xs)%256=x := by omega
    have hq : (x+256*pack xs)/256=pack xs := by omega
    simp only [List.length_cons,pack,digits,hr,hq]
    rw [ih (fun y hy => bounded y (by simp [hy]))]

/-- Equality of packed, fixed-length incidence lists is actual equality. -/
theorem pack_injective_on {xs ys : List Nat} (same : xs.length=ys.length)
    (xb : ∀ x∈xs,x<256) (yb : ∀ y∈ys,y<256) (codes : pack xs=pack ys) : xs=ys := by
  calc
    xs = digits xs.length (pack xs) := (recover xs xb).symm
    _ = digits ys.length (pack ys) := by rw [same,codes]
    _ = ys := recover ys yb

def eightBits (a b c d e f g h : Bool) : Nat :=
  (if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+(if d then 8 else 0)+
  (if e then 16 else 0)+(if f then 32 else 0)+(if g then 64 else 0)+(if h then 128 else 0)

private theorem bits_table :
    ∀ a b c d e f g h : Bool, ∀ i : Fin 8,
      (eightBits a b c d e f g h).testBit i.val=[a,b,c,d,e,f,g,h][i.val]! := by
  decide +kernel

def column (F : Fin 8 → Fin 13 → Bool) (v : Fin 13) :=
  eightBits (F 0 v) (F 1 v) (F 2 v) (F 3 v) (F 4 v) (F 5 v) (F 6 v) (F 7 v)

private theorem get_column (F : Fin 8 → Fin 13 → Bool) (v : Fin 13) (i : Fin 8) :
    (column F v).testBit i.val=F i v := by
  unfold column
  rw [bits_table]
  fin_cases i <;> rfl

/-- A marked eight-line normal form supplies an actual two-sided bijection
of the thirteen points, respecting every incidence of every large line. -/
theorem eight_line_point_isomorphism (A B : Fin 8 → Fin 13 → Bool)
    (columns : ((List.finRange 13).map (column A)).Perm
      ((List.finRange 13).map (column B))) :
    ∃ f g : Fin 13 → Fin 13, (∀ v,g (f v)=v) ∧ (∀ v,f (g v)=v) ∧
      (∀ i v,A i v=true ↔ B i (f v)=true) := by
  let decode := fun x : Nat => fun i : Fin 8 => x.testBit i.val=true
  have forms := columns.map decode
  have read (F : Fin 8 → Fin 13 → Bool) :
      decode ∘ column F=E19Incidence.signature (fun i v => F i v=true) := by
    funext v i
    simp only [Function.comp_apply,decode,E19Incidence.signature,get_column]
  rw [List.map_map,List.map_map,read,read] at forms
  obtain ⟨f,g,left,right,incidence,_⟩ := E19Canonical.represent
    (fun i v => A i v=true) (fun i v => B i v=true) (List.finRange 13) (List.finRange 13)
    (List.nodup_finRange _) (List.nodup_finRange _)
    (fun _ v _ => List.mem_finRange v) (fun _ v _ => List.mem_finRange v) forms
  exact ⟨f,g,left,right,incidence⟩

#print axioms pack_injective_on
#print axioms eight_line_point_isomorphism
end Erdos19.EightTransport
