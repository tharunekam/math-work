import WitegTerminalTable
import WitegDirective
namespace WitegRawTerminals
open WitegForest WitegRawProducts WitegTerminalDyadicBound WitegTerminalTable WitegTerminalColumns WitegStrictPools

theorem raw_value (a b : Fraction) : Fraction.value (raw a b) = Fraction.value a * Fraction.value b := by
  simp only [Fraction.value,raw,Rat.mkRat_mul_mkRat,Int.natCast_mul]

theorem scaled_value {a b : Fraction} (h : scales a b) : Fraction.value a = Fraction.value b := by
  obtain ⟨k,hk,hn,hd⟩ := h
  simp only [Fraction.value,hn,hd,Int.natCast_mul,Rat.mkRat_mul_left (Nat.ne_of_gt hk)]

structure Packet where
  small : List Nat
  major : Fraction

def build (P : Nat → Bool) (cut : Nat) : Nat → Nat → Packet :=
  Nat.rec (motive := fun _ => Nat → Packet) (fun _ => ⟨[],Fraction.one⟩)
    (fun _ go x => if cut ≤ x then ⟨[],bound x⟩ else
      match go (2*x) with
      | ⟨xs,q⟩ => ⟨if P (x-1) then x::xs else xs,q⟩)

def column (c : Packet) : Column := ⟨c.small,Fraction.value c.major⟩

private theorem unit : Fraction.value Fraction.one = (1:Rat) := by decide +kernel

private theorem build_succ (P : Nat → Bool) (cut n x : Nat) :
    build P cut (n+1) x = (if cut ≤ x then ⟨[],bound x⟩ else
      match build P cut n (2*x) with
      | ⟨xs,q⟩ => ⟨if P (x-1) then x::xs else xs,q⟩) := rfl

theorem build_eq (P : Nat → Bool) (cut n x : Nat) :
    column (build P cut n x) = prepare P cut n x := by
  induction n generalizing x with
  | zero =>
    change (⟨[],Fraction.value Fraction.one⟩ : Column) = ⟨[],1⟩
    rw [unit]
  | succ n ih =>
    rw [build_succ,prepare]
    split
    · rfl
    · have h := ih (2*x)
      cases hx : build P cut n (2*x) with
      | mk xs q =>
        rw [hx] at h
        rw [← h]
        cases P (x-1) <;> simp [column]

def join (a b : Packet) : Packet := ⟨a.small++b.small,raw a.major b.major⟩

def table (w e cut : Nat) : Packet :=
  let z := 2^e
  let k := max 100 (z.log2+13)
  let i := max 5 ((z.log2+13)/w.log2)
  ((List.range (i+1)).map (w^·)).foldr
    (fun wi rest => join (build (WitegPrimitive.permit w) cut k (2*wi)) rest)
    ⟨[],Fraction.one⟩

def read (L : Nat) (xs : List Nat) (acc : Fraction) : Fraction :=
  xs.foldl (fun f x => if L ≤ x-1 then raw f (cost x) else f) acc

def valueAt (tail : Fraction) (p : Packet) (L : Nat) : Fraction :=
  read L p.small (raw tail p.major)

private theorem read_eq (L : Nat) (xs : List Nat) (a : Fraction) :
    Fraction.value (read L xs a) = Fraction.value a *
      prodBy (fun x => if L ≤ x-1 then Fraction.value (cost x) else 1) xs := by
  induction xs generalizing a with
  | nil => exact (Rat.mul_one _).symm
  | cons x xs ih =>
    simp only [read,List.foldl_cons] at *
    split
    · rename_i h
      simp only [prodBy,if_pos h,ih,raw_value,Rat.mul_assoc]
    · rename_i h
      simp only [prodBy,if_neg h,ih,Rat.one_mul]

private theorem app {α : Type} (f : α → Rat) (xs ys : List α) :
    prodBy f (xs++ys) = prodBy f xs * prodBy f ys := by
  induction xs with | nil => exact (Rat.one_mul _).symm | cons x xs ih => simp only [List.cons_append,prodBy,ih,Rat.mul_assoc]

local instance : Std.Associative (α := Rat) (·*·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (·*·) := ⟨Rat.mul_comm⟩

private theorem join_eq (L : Nat) (a b : Packet) :
    eval L (column (join a b)) = eval L (column a) * eval L (column b) := by
  simp only [eval,column,join,raw_value,app]; ac_rfl

theorem value_eq (w e cut L : Nat) (tail : Fraction) :
    Fraction.value (valueAt tail (table w e cut) L) = tablePrice tail (prepareRow w e cut) L := by
  have folded (xs : List Nat) (k : Nat) :
      eval L (column (xs.foldr (fun wi b => join (build (WitegPrimitive.permit w) cut k (2*wi)) b)
        ⟨[],Fraction.one⟩)) =
      prodBy (eval L) (xs.map (fun wi => prepare (WitegDonorFilter.permitted w) cut k (2*wi))) := by
    induction xs with
    | nil =>
      simp only [List.foldr_nil,List.map_nil,prodBy,eval,column,unit,Rat.one_mul]
    | cons x xs ih =>
      simp only [List.foldr_cons,List.map_cons,prodBy,join_eq]
      rw [ih,build_eq,WitegPrimitive.permit_eq]
  unfold valueAt
  rw [read_eq,raw_value]
  calc _ = Fraction.value tail * eval L (column (table w e cut)) := by unfold eval column; ac_rfl
       _ = tablePrice tail (prepareRow w e cut) L := by
         unfold tablePrice table prepareRow
         rw [folded]

#print axioms value_eq
end WitegRawTerminals
