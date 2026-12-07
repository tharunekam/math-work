import Init

namespace Erdos132.GaussianGrid
abbrev P:=Int×Int

def anchor : List P := [(0,0),(1,0),(0,1),(-1,0)]
def steps : List P := [(1,0),(-1,0),(0,1),(0,-1)]
def add (x y:P) : P := (x.1+y.1,x.2+y.2)
def sub (x y:P) : P := (x.1-y.1,x.2-y.2)
def twist (u v:P) : P := (u.1*v.1+u.2*v.2,u.2*v.1-u.1*v.2)
def zero (p x : Int) := if p=0 then x==0 else x%p==0
def put (p:Int) (x:P) : P := if p=0 then x else (x.1%p,x.2%p)
def standard (p:Int) (x:P) := zero p x.1 || zero p x.2 || zero p (x.1-x.2) || zero p (x.1+x.2)
def allowed (p:Int) (u:Option P) (x:P) := anchor.all fun t=>
  standard p (sub x t) || match u with
  | none=>false
  | some v=>standard p (twist v (sub x t))
structure Site where
  pos : P
  /-- The unique outgoing arc uses an index in 0,...,3, or the sentinel 4. -/
  out : Nat
deriving DecidableEq,Repr

def target (p:Int) (x:Site) : Option P :=
  (steps[x.out]?).map (fun d=>put p (add x.pos d))

/-- The first test proves closure under all allowable square steps. The second
proves that every unoriented internal edge can be accounted for by one of
its endpoints using that endpoint's single stored outgoing step. -/
def check (p:Int) (u:Option P) (c:List Site) : Bool :=
  (c.any (fun z=>z.pos==(0,0))) && decide ((c.map Site.pos).Nodup) &&
  (c.all fun x=>steps.all fun d=>
    let y:=put p (add x.pos d)
    !(allowed p u y) || c.any (fun v=>v.pos==y)) &&
  (c.all fun x=>c.all fun y=>
    !(steps.any (fun d=>put p (add x.pos d)==y.pos)) ||
      target p x==some y.pos || target p y==some x.pos)

end Erdos132.GaussianGrid
