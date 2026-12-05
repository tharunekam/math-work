namespace BudgetWalk.Market.Rebate.Shared
open Ambient Mask Book Lanes Prices Loss

inductive Routes where
  | nil
  | node (floor index : Nat) (claim : Claim) (discounts : List Pair) (children siblings : Routes)
  deriving Lean.ToExpr

def pick : Nat → List Board → Option Board
  | _, [] => none
  | 0, b::_ => some b
  | n+1, _::bs => pick n bs

theorem pick_mem : ∀ n bs b, pick n bs = some b → b ∈ bs
  | n, [], _, h => by cases n <;> simp [pick] at h
  | 0, a::as, b, h => by cases h; exact List.mem_cons_self
  | n+1, a::as, b, h => List.mem_cons_of_mem _ (pick_mem n as b h)

def follow (boards : List Board) (out : Nat → Nat → List Nat → Bool) :
    Routes → Nat → Nat → List Nat → Bool
  | .nil,_,_,_ => false
  | .node f j c ds kids rest,N,t,O =>
    if f=N then match pick j boards with
      | none => false
      | some b => accepts b c ds (fun n u os => follow boards out kids n u os || out n u os) N t O
    else follow boards out rest N t O

theorem follow_sound (boards : List Board) (good : ∀ b∈boards, BoardSound b)
    (out : Nat → Nat → List Nat → Bool) (closed : ∀ n t os, out n t os=true → Dead n t os) :
    ∀ ns n t os, follow boards out ns n t os=true → Dead n t os
  | .nil, _, _, _, h => by simp [follow] at h
  | .node f j c ds kids rest, n,t,os,h => by
    simp only [follow] at h
    split at h
    · cases g : pick j boards with
      | none => simp [g] at h
      | some b =>
        simp only [g] at h
        apply accepts_sound (good b (pick_mem j boards b g)) c ds _ _ h
        intro k u O yes
        simp only [Bool.or_eq_true] at yes
        rcases yes with inside | outside
        · exact follow_sound boards good out closed kids k u O inside
        · exact closed k u O outside
    · exact follow_sound boards good out closed rest n t os h

structure Parts where
  key : Key
  boards : List Board
  routes : Routes
  deriving Lean.ToExpr

def Checked (pool : Nat → RowData) (cut : Nat → Nat → List Nat → Bool) (p : Parts) : Prop :=
  p.boards.all (boardOK pool)=true ∧ follow p.boards cut p.routes p.key.N p.key.t p.key.O=true

theorem close {pool : Nat → RowData} (valid : ∀ w,(pool w).valid=true)
    {cut : Nat → Nat → List Nat → Bool} (closed : ∀ n t os,cut n t os=true → Dead n t os)
    (p : Parts) (h : Checked pool cut p) : Dead p.key.N p.key.t p.key.O :=
  follow_sound p.boards (fun b hb => audit valid b (List.all_eq_true.mp h.1 b hb))
    cut closed p.routes p.key.N p.key.t p.key.O h.2

def flatten : Nat → TreeTrace → List Trace
  | 0, .node r _ => [r]
  | n+1, .node r cs => r :: cs.flatMap (flatten n)

def chunks (cap : Nat) (xs : List Trace) : List (List Trace) := Id.run do
  let mut done : Array (List Trace) := #[]
  let mut part : Array Trace := #[]
  for x in xs do
    if part.size=cap then
      done := done.push part.toList
      part := #[]
    part := part.push x
  if 0<part.size then done := done.push part.toList
  return done.toList

abbrev Index := Std.HashMap (Nat × Nat × List Nat) (Nat × Nat)

def routes (ix : Index) : Nat → List TreeTrace → Routes
  | 0,_ => .nil
  | n+1,ts => ts.foldr (fun t rest => match t with
    | .node r kids =>
      let pos := ix.getD (r.key.N,r.key.t,r.key.O) (0,0)
      .node r.key.N pos.1 ⟨pos.2,r.v,r.exactFlag,r.picks⟩ r.bills (routes ix n kids) rest) .nil

def certificate (pool : Nat → RowData) (cut : Nat → Nat → List Nat → Bool)
    (cap N t : Nat) (O : List Nat) (guide : Nat) : Parts := Id.run do
  let tree := (exploreGuided pool cut 48 N t O guide).1
  let xs := flatten 48 tree
  let kinds := xs.partition (fun r => decide r.key.O.Nodup)
  let plans := chunks cap kinds.1 ++ chunks cap kinds.2
  let mut bs : Array Board := #[]
  let mut ix : Index := {}
  for chunk in plans do
    let rs := chunk.mergeSort (fun a b => a.high ≤ b.high)
    let mut lane := 0
    for r in rs do
      ix := ix.insert (r.key.N,r.key.t,r.key.O) (bs.size,lane)
      lane := lane+1
    bs := bs.push (Market.make pool (rs.map (fun r => ⟨r.key,r.low,r.high,r.v,r.exactFlag,r.picks⟩)))
  return ⟨⟨N,t,O⟩,bs.toList,routes ix 49 [tree]⟩
end BudgetWalk.Market.Rebate.Shared
