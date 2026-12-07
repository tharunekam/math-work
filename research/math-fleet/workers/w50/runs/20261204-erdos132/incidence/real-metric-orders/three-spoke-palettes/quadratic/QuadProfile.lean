import Mathlib.NumberTheory.Zsqrtd.Basic

namespace Erdos132.QuadraticPalette

abbrev K := Zsqrtd (3 : ℤ)
abbrev Profile := K × K × K

def low : K := ⟨2,-1⟩
def high : K := ⟨2,1⟩
def palette : List K := [low,1,2,high,6]
def withZero : List K := 0 :: palette

structure Frame where
  d : K
  e : K
  m : K
  line : Bool

def Frame.cross (f : Frame) := f.d+f.e-f.m
def Frame.det (f : Frame) := 4*f.d*f.e-f.cross^2
def Frame.den (f : Frame) := if f.line then 4*f.d else f.det
def Frame.U (f : Frame) (p : Profile) := p.1+f.d-p.2.1
def Frame.V (f : Frame) (p : Profile) := p.1+f.e-p.2.2
def Frame.form (f : Frame) (x y : K) :=
  if f.line then x^2 else f.e*x^2-f.cross*x*y+f.d*y^2

def Frame.pair (f : Frame) (p q : Profile) :=
  f.form (f.U p-f.U q) (f.V p-f.V q)

def Frame.hit (f : Frame) (p q : Profile) : Bool :=
  decide (f.pair p q=f.den*f.d)

def Frame.adj (f : Frame) (p q : Profile) : Bool :=
  palette.any (fun d => decide (f.pair p q=f.den*d))

def Frame.valid (f : Frame) (p : Profile) : Bool :=
  (!f.line || decide (p.1=p.2.2)) &&
    decide (f.form (f.U p) (f.V p)=f.den*p.1)

def Frame.pool (f : Frame) : List Profile := do
  let r ← withZero
  let s ← withZero
  let t ← withZero
  if f.valid (r,s,t) then [(r,s,t)] else []

/-- A clique search on a finite pool, with its target-edge count updated
once per new vertex. Any subset of a permissible physical set is visited. -/
def search {α : Type*} (adj hit : α → α → Bool) :
    ℕ → List α → List α → ℕ → Bool
  | 0, chosen, available, edges => decide (edges≤chosen.length) && available.isEmpty
  | k+1, chosen, available, edges =>
    decide (edges≤chosen.length) &&
      match available with
      | [] => true
      | v::vs =>
        search adj hit k chosen vs edges &&
        search adj hit k (v::chosen) (vs.filter (adj v))
          (edges + (chosen.filter (hit v)).length)

def Frame.check (f : Frame) : Bool :=
  if f.den=0 then true else search f.adj f.hit f.pool.length [] f.pool 0

def checked (d : K) : Bool :=
  (Frame.mk d 0 d true).check &&
    palette.all (fun e => palette.all (fun m => (Frame.mk d e m false).check))

end Erdos132.QuadraticPalette
