module
public import CoverageCore
public section
namespace Erdos132.Coverage.SixCubic

structure Ops (α : Type) where
  ofInt : Int → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α

@[expose] def integer : Ops Int := ⟨id, (·+·), (·-·), (·*·)⟩

structure Three (α : Type) where
  a : α
  b : α
  c : α

structure Minor where
  base : Fin 6
  rows : Three (Fin 6)
  cols : Three (Fin 6)

inductive Factor where
  | variable (c : Fin 4) (lo hi : Fin 6)
  | difference (a b : Fin 4)

structure Cert where
  scale : Int
  factors : Three Factor
  terms : List (Int × Minor)

abbrev Values (α : Type) := Fin 4 → α

@[expose] def palette (a b c d : Int) : Values Int :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

/-- Values at the four coordinate vectors, twelve signed pair sums, and four triple sums. -/
@[expose] def samples : List (Values Int) :=
  [palette 1 0 0 0, palette 0 1 0 0, palette 0 0 1 0, palette 0 0 0 1,
   palette 1 1 0 0, palette 1 (-1) 0 0, palette 1 0 1 0, palette 1 0 (-1) 0,
   palette 1 0 0 1, palette 1 0 0 (-1), palette 0 1 1 0, palette 0 1 (-1) 0,
   palette 0 1 0 1, palette 0 1 0 (-1), palette 0 0 1 1, palette 0 0 1 (-1),
   palette 1 1 1 0, palette 1 1 0 1, palette 1 0 1 1, palette 0 1 1 1]

@[expose] def value {α : Type} (op : Ops α) (x : Values α) : Factor → α
  | .variable c _ _ => x c
  | .difference a b => op.sub (x a) (x b)

@[expose] def valid (code : Nat) : Factor → Bool
  | .variable c i j => decide (i < j) && (packed 6 code i j == c)
  | .difference a b => a != b

@[expose] def edge {α : Type} (op : Ops α) (code : Nat) (x : Values α) (i j : Fin 6) : α :=
  if i = j then op.ofInt 0 else x (packed 6 code (lower i j) (upper i j))

@[expose] def gram {α : Type} (op : Ops α) (code : Nat) (x : Values α) (o i j : Fin 6) : α :=
  op.sub (op.add (edge op code x o i) (edge op code x o j)) (edge op code x i j)

@[expose] def minor {α : Type} (op : Ops α) (code : Nat) (x : Values α) (m : Minor) : α :=
  let g := gram op code x m.base
  let entry (i j : Fin 6) := g i j
  let pair (i j : Fin 6) := op.sub (op.mul (entry m.rows.b i) (entry m.rows.c j))
    (op.mul (entry m.rows.b j) (entry m.rows.c i))
  op.add (op.sub (op.mul (entry m.rows.a m.cols.a) (pair m.cols.b m.cols.c))
                 (op.mul (entry m.rows.a m.cols.b) (pair m.cols.a m.cols.c)))
         (op.mul (entry m.rows.a m.cols.c) (pair m.cols.a m.cols.b))

@[expose] def total {α : Type} (op : Ops α) (code : Nat) (x : Values α) :
    List (Int × Minor) → α
  | [] => op.ofInt 0
  | (w,m)::rest => op.add (op.mul (op.ofInt w) (minor op code x m)) (total op code x rest)

@[expose] def left {α : Type} (op : Ops α) (x : Values α) (c : Cert) : α :=
  op.mul (op.ofInt c.scale) (op.mul (op.mul (value op x c.factors.a) (value op x c.factors.b))
    (value op x c.factors.c))

@[expose] def check (code : Nat) (c : Cert) : Bool :=
  (c.scale != 0) && valid code c.factors.a && valid code c.factors.b && valid code c.factors.c &&
  samples.all (fun x => left integer x c == total integer code x c.terms)

end Erdos132.Coverage.SixCubic
