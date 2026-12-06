import Std
import Init.Omega

namespace Erdos132.ElevenTemplateBudget

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

structure Counts where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
deriving DecidableEq, Repr

structure Model where
  base : Counts
  rows : List Counts
deriving DecidableEq, Repr

def colors : List Nat := [0,1,2,3,4]
def values (p : Counts) : List Nat := [p.a,p.b,p.c,p.d,p.e]
def total (p : Counts) : Nat := p.a+p.b+p.c+p.d+p.e
def entry (p : Counts) : Nat → Nat
  | 0 => p.a | 1 => p.b | 2 => p.c | 3 => p.d | _ => p.e

def add (p q : Counts) : Counts := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d,p.e+q.e⟩

def increments (n : Nat) : List Counts :=
  (List.range (n+1)).flatMap fun a =>
  (List.range (n-a+1)).flatMap fun b =>
  (List.range (n-a-b+1)).flatMap fun c =>
  (List.range (n-a-b-c+1)).map fun d => ⟨a,b,c,d,n-a-b-c-d⟩

theorem mem_increments (p : Counts) {n : Nat} (sum : total p = n) : p ∈ increments n := by
  obtain ⟨a,b,c,d,e⟩ := p
  change a+b+c+d+e = n at sum
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨b,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨c,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  refine ⟨d,List.mem_range.mpr (by omega),?_⟩
  have rest : n-a-b-c-d=e := by omega
  simp [rest]

def histogram (xs : List Nat) : Counts :=
  ⟨xs.count 0,xs.count 1,xs.count 2,xs.count 3,xs.count 4⟩

def pairs : List (Nat × Nat) :=
  (List.range 10).flatMap fun i =>
    ((List.range 10).filter (fun j => decide (i<j))).map (fun j => (i,j))

def fromWord (word : List Nat) : Model :=
  let edges := pairs.zip word
  ⟨histogram word, (List.range 10).map fun v =>
    histogram ((edges.filter fun z => z.1.1 == v || z.1.2 == v).map Prod.snd)⟩

/-- Delete an old vertex with the supplied ten-site row. Its new edge has
colour k and must be removed as well. -/
def deleted (p row : Counts) (k : Nat) : Counts :=
  ⟨p.a-row.a-(if k=0 then 1 else 0),p.b-row.b-(if k=1 then 1 else 0),
   p.c-row.c-(if k=2 then 1 else 0),p.d-row.d-(if k=3 then 1 else 0),
   p.e-row.e-(if k=4 then 1 else 0)⟩

def extremes (p : Counts) : Nat × Nat :=
  (min p.a (min p.b (min p.c (min p.d p.e))),max p.a (max p.b (max p.c (max p.d p.e))))

def allowed : List (Nat × Nat) := [(3,13),(5,15),(3,18),(2,15),(2,18),(9,9),(5,10),(3,14),(1,19),(1,18),(2,16),(2,17),(3,16),(3,15)]

def permits (full added row : Counts) (k : Nat) : Bool :=
  decide (0 < entry added k) && allowed.contains (extremes (deleted full row k))

def necessary (m : Model) (added : Counts) : Bool :=
  let full := add m.base added
  (m.rows.all fun row => colors.any (permits full added row)) &&
    colors.all fun k => decide (entry added k ≤ (m.rows.filter fun row => permits full added row k).length)

def rareCount (full : Counts) : Nat := ((values full).filter fun n => decide (n≤11)).length

def good (m : Model) (added : Counts) : Bool :=
  decide (2 ≤ rareCount (add m.base added)) || !necessary m added

def model6 : Model := ⟨⟨9,13,8,12,3⟩,[⟨3,2,2,2,0⟩,⟨2,2,1,3,1⟩,⟨2,2,1,3,1⟩,⟨1,2,2,3,1⟩,⟨1,2,2,3,1⟩,⟨2,3,2,2,0⟩,⟨2,3,2,2,0⟩,⟨1,3,1,3,1⟩,⟨1,3,1,3,1⟩,⟨3,4,2,0,0⟩]⟩
def word6 : List Nat := [0,0,1,1,2,2,3,3,0,4,1,3,3,1,2,3,0,3,1,1,3,3,2,0,2,3,0,3,4,2,0,3,4,3,2,2,0,1,1,1,0,1,1,1,1]
theorem fromWord6 : fromWord word6 = model6 := by decide
theorem check6 : (increments 10).all (good model6) = true := by decide

def model19 : Model := ⟨⟨5,5,15,15,5⟩,[⟨2,1,4,2,0⟩,⟨2,1,4,2,0⟩,⟨2,1,4,2,0⟩,⟨0,1,2,4,2⟩,⟨0,1,2,4,2⟩,⟨0,1,2,4,2⟩,⟨2,1,4,2,0⟩,⟨2,1,4,2,0⟩,⟨0,1,2,4,2⟩,⟨0,1,2,4,2⟩]⟩
def word19 : List Nat := [0,0,1,2,2,2,2,3,3,2,3,3,2,2,0,2,1,3,2,3,0,2,1,2,4,4,2,2,3,3,3,3,1,4,3,1,3,3,4,0,3,2,2,3,4]
theorem fromWord19 : fromWord word19 = model19 := by decide
theorem check19 : (increments 10).all (good model19) = true := by decide

def model23 : Model := ⟨⟨3,9,6,18,9⟩,[⟨2,2,2,2,1⟩,⟨2,2,2,2,1⟩,⟨2,2,2,2,1⟩,⟨0,2,1,4,2⟩,⟨0,2,1,4,2⟩,⟨0,2,1,4,2⟩,⟨0,2,1,4,2⟩,⟨0,2,1,4,2⟩,⟨0,2,1,4,2⟩,⟨0,0,0,6,3⟩]⟩
def word23 : List Nat := [0,0,1,2,3,1,3,2,4,0,2,3,1,3,2,1,4,3,1,2,2,1,3,4,4,4,1,3,3,3,4,3,1,3,3,3,3,1,3,4,4,3,4,3,3]
theorem fromWord23 : fromWord word23 = model23 := by decide
theorem check23 : (increments 10).all (good model23) = true := by decide

def model24 : Model := ⟨⟨11,15,9,8,2⟩,[⟨3,2,2,2,0⟩,⟨2,2,2,2,1⟩,⟨2,2,3,1,1⟩,⟨2,2,3,1,1⟩,⟨1,3,3,2,0⟩,⟨3,3,1,2,0⟩,⟨2,3,2,1,1⟩,⟨1,4,2,2,0⟩,⟨3,4,0,2,0⟩,⟨3,5,0,1,0⟩]⟩
def word24 : List Nat := [0,0,1,2,3,2,3,1,0,4,1,3,1,2,2,3,0,2,2,2,3,1,1,0,2,0,4,2,0,3,1,1,0,3,1,0,3,0,1,1,0,1,1,1,1]
theorem fromWord24 : fromWord word24 = model24 := by decide
theorem check24 : (increments 10).all (good model24) = true := by decide

def model48 : Model := ⟨⟨7,2,8,18,10⟩,[⟨3,1,2,2,1⟩,⟨3,1,1,2,2⟩,⟨2,1,2,3,1⟩,⟨2,0,2,3,2⟩,⟨1,1,2,3,2⟩,⟨2,0,1,4,2⟩,⟨0,0,2,4,3⟩,⟨1,0,1,4,3⟩,⟨0,0,2,5,2⟩,⟨0,0,1,6,2⟩]⟩
def word48 : List Nat := [0,1,0,2,3,3,0,2,4,3,0,1,0,4,4,3,2,2,0,0,2,3,3,4,3,4,2,3,4,3,3,4,4,2,3,3,2,4,3,4,3,3,3,3,3]
theorem fromWord48 : fromWord word48 = model48 := by decide
theorem check48 : (increments 10).all (good model48) = true := by decide

def model62 : Model := ⟨⟨9,9,9,9,9⟩,[⟨1,2,2,2,2⟩,⟨9,0,0,0,0⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩]⟩
def word62 : List Nat := [0,1,1,2,2,3,4,4,3,0,0,0,0,0,0,0,0,1,3,4,4,3,2,2,4,3,2,2,3,4,4,1,2,1,3,3,1,2,1,4,1,2,3,1,4]
theorem fromWord62 : fromWord word62 = model62 := by decide
theorem check62 : (increments 10).all (good model62) = true := by decide

def model63 : Model := ⟨⟨5,10,10,10,10⟩,[⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩]⟩
def word63 : List Nat := [0,1,1,2,2,3,4,4,3,2,2,1,1,4,3,3,4,4,0,3,2,4,1,3,3,0,3,1,4,2,4,1,3,2,4,4,2,3,1,2,0,1,1,0,2]
theorem fromWord63 : fromWord word63 = model63 := by decide
theorem check63 : (increments 10).all (good model63) = true := by decide

def model77 : Model := ⟨⟨14,3,10,10,8⟩,[⟨2,1,2,2,2⟩,⟨2,1,2,2,2⟩,⟨2,1,3,2,1⟩,⟨2,1,3,2,1⟩,⟨3,0,2,3,1⟩,⟨3,0,2,3,1⟩,⟨3,1,3,0,2⟩,⟨3,1,3,0,2⟩,⟨4,0,0,3,2⟩,⟨4,0,0,3,2⟩]⟩
def word77 : List Nat := [0,1,2,0,3,2,4,3,4,2,1,3,0,4,2,4,3,4,2,3,0,2,3,0,3,2,2,0,0,3,4,2,0,0,3,0,2,3,0,1,4,0,0,4,0]
theorem fromWord77 : fromWord word77 = model77 := by decide
theorem check77 : (increments 10).all (good model77) = true := by decide

def model108 : Model := ⟨⟨8,6,11,2,18⟩,[⟨2,2,2,1,2⟩,⟨2,2,2,1,2⟩,⟨2,1,3,0,3⟩,⟨2,1,3,0,3⟩,⟨1,2,2,1,3⟩,⟨1,2,2,1,3⟩,⟨2,2,1,0,4⟩,⟨1,0,3,0,5⟩,⟨1,0,3,0,5⟩,⟨2,0,1,0,6⟩]⟩
def word108 : List Nat := [0,1,2,1,3,4,4,2,0,2,1,3,1,4,2,4,0,0,2,4,0,2,4,4,4,2,0,4,2,4,4,1,2,0,4,1,0,2,4,4,4,2,4,4,4]
theorem fromWord108 : fromWord word108 = model108 := by decide
theorem check108 : (increments 10).all (good model108) = true := by decide

def model116 : Model := ⟨⟨1,19,6,11,8⟩,[⟨1,3,2,2,1⟩,⟨1,3,2,2,1⟩,⟨0,3,2,2,2⟩,⟨0,3,2,2,2⟩,⟨0,3,2,2,2⟩,⟨0,3,2,2,2⟩,⟨0,4,0,3,2⟩,⟨0,4,0,3,2⟩,⟨0,6,0,2,1⟩,⟨0,6,0,2,1⟩]⟩
def word116 : List Nat := [0,1,2,2,1,3,3,1,4,2,1,1,2,3,3,4,1,4,2,3,4,1,1,3,3,2,4,1,3,1,4,1,4,3,1,1,4,1,3,3,1,1,1,1,1]
theorem fromWord116 : fromWord word116 = model116 := by decide
theorem check116 : (increments 10).all (good model116) = true := by decide

def model131 : Model := ⟨⟨7,18,1,11,8⟩,[⟨3,2,1,2,1⟩,⟨3,2,0,2,2⟩,⟨2,3,0,2,2⟩,⟨1,3,1,2,2⟩,⟨1,3,0,3,2⟩,⟨3,3,0,2,1⟩,⟨1,4,0,2,2⟩,⟨0,5,0,3,1⟩,⟨0,5,0,2,2⟩,⟨0,6,0,2,1⟩]⟩
def word131 : List Nat := [0,1,2,3,0,0,3,1,4,3,4,0,0,1,1,4,3,0,4,0,4,1,1,3,3,1,1,3,4,1,1,4,3,1,1,3,4,3,1,1,3,1,1,1,1]
theorem fromWord131 : fromWord word131 = model131 := by decide
theorem check131 : (increments 10).all (good model131) = true := by decide

def model133 : Model := ⟨⟨9,9,15,10,2⟩,[⟨3,2,2,1,1⟩,⟨3,2,2,2,0⟩,⟨2,2,2,2,1⟩,⟨2,2,3,2,0⟩,⟨2,2,3,2,0⟩,⟨3,0,3,2,1⟩,⟨1,2,3,3,0⟩,⟨2,2,3,1,1⟩,⟨0,2,4,3,0⟩,⟨0,2,5,2,0⟩]⟩
def word133 : List Nat := [0,1,2,3,0,0,4,2,1,2,3,0,0,2,1,1,3,2,0,4,3,0,3,1,1,0,1,0,2,3,2,1,3,2,2,3,2,3,2,2,3,2,1,2,2]
theorem fromWord133 : fromWord word133 = model133 := by decide
theorem check133 : (increments 10).all (good model133) = true := by decide

def model139 : Model := ⟨⟨9,9,9,9,9⟩,[⟨2,2,1,2,2⟩,⟨2,1,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨2,2,2,2,1⟩,⟨2,2,1,2,2⟩,⟨2,2,2,1,2⟩,⟨2,1,2,2,2⟩,⟨2,2,2,1,2⟩,⟨2,2,2,2,1⟩]⟩
def word139 : List Nat := [0,1,2,3,0,4,3,1,4,4,2,0,3,3,4,2,1,3,3,2,0,2,4,1,1,1,4,4,0,3,4,0,1,2,2,1,0,4,3,2,1,2,3,0,0]
theorem fromWord139 : fromWord word139 = model139 := by decide
theorem check139 : (increments 10).all (good model139) = true := by decide

def model145 : Model := ⟨⟨10,9,2,16,8⟩,[⟨2,3,1,1,2⟩,⟨3,2,0,2,2⟩,⟨2,3,0,3,1⟩,⟨2,2,1,3,1⟩,⟨2,2,0,3,2⟩,⟨1,3,1,3,1⟩,⟨1,2,1,3,2⟩,⟨2,1,0,4,2⟩,⟨3,0,0,5,1⟩,⟨2,0,0,5,2⟩]⟩
def word145 : List Nat := [0,1,2,3,1,4,1,0,4,1,0,4,3,1,4,0,3,4,0,1,3,3,3,0,1,3,1,3,0,3,1,3,4,3,0,2,0,4,3,0,3,4,3,3,3]
theorem fromWord145 : fromWord word145 = model145 := by decide
theorem check145 : (increments 10).all (good model145) = true := by decide

def model146 : Model := ⟨⟨8,7,11,2,17⟩,[⟨2,3,2,1,1⟩,⟨2,2,2,1,2⟩,⟨2,3,1,0,3⟩,⟨1,2,3,0,3⟩,⟨2,1,2,1,3⟩,⟨1,2,2,1,3⟩,⟨2,0,3,0,4⟩,⟨1,1,3,0,4⟩,⟨1,0,3,0,5⟩,⟨2,0,1,0,6⟩]⟩
def word146 : List Nat := [0,1,2,3,1,4,1,2,0,4,1,1,3,2,2,4,0,1,0,1,0,4,4,2,2,4,4,0,2,4,4,0,4,2,4,2,2,0,4,2,4,4,4,4,4]
theorem fromWord146 : fromWord word146 = model146 := by decide
theorem check146 : (increments 10).all (good model146) = true := by decide

def model147 : Model := ⟨⟨2,8,8,10,17⟩,[⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨0,3,2,2,2⟩,⟨1,2,2,1,3⟩,⟨0,2,1,3,3⟩,⟨1,3,1,1,3⟩,⟨0,2,1,2,4⟩,⟨0,0,2,2,5⟩,⟨0,0,2,2,5⟩,⟨0,0,1,3,5⟩]⟩
def word147 : List Nat := [0,1,2,3,1,4,2,4,3,2,1,3,4,1,4,2,3,4,1,1,3,3,2,4,1,0,4,2,3,4,4,2,4,4,3,1,4,3,2,3,4,4,4,4,4]
theorem fromWord147 : fromWord word147 = model147 := by decide
theorem check147 : (increments 10).all (good model147) = true := by decide

def model157 : Model := ⟨⟨3,9,8,16,9⟩,[⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨1,2,3,2,1⟩,⟨1,2,3,2,1⟩,⟨1,2,2,3,1⟩,⟨1,2,2,3,1⟩,⟨0,2,0,4,3⟩,⟨0,0,2,4,3⟩,⟨0,2,0,5,2⟩,⟨0,2,0,5,2⟩]⟩
def word157 : List Nat := [0,1,2,3,2,4,4,1,3,2,1,2,3,4,4,3,1,3,2,0,3,2,1,4,0,2,3,2,4,1,1,1,3,4,3,1,3,3,4,4,3,3,3,3,3]
theorem fromWord157 : fromWord word157 = model157 := by decide
theorem check157 : (increments 10).all (good model157) = true := by decide

def model189 : Model := ⟨⟨8,15,10,9,3⟩,[⟨2,1,3,2,1⟩,⟨2,2,3,1,1⟩,⟨2,2,3,1,1⟩,⟨1,3,3,1,1⟩,⟨1,3,2,3,0⟩,⟨1,3,2,2,1⟩,⟨2,3,2,1,1⟩,⟨1,4,2,2,0⟩,⟨2,4,0,3,0⟩,⟨2,5,0,2,0⟩]⟩
def word189 : List Nat := [0,1,2,3,4,2,2,3,0,2,1,2,2,4,3,1,0,4,1,2,0,2,0,3,2,0,2,1,1,3,3,1,0,3,1,1,1,3,1,3,0,1,1,1,1]
theorem fromWord189 : fromWord word189 = model189 := by decide
theorem check189 : (increments 10).all (good model189) = true := by decide

def model191 : Model := ⟨⟨1,11,6,9,18⟩,[⟨1,2,2,2,2⟩,⟨1,2,2,2,2⟩,⟨0,3,2,2,2⟩,⟨0,2,2,2,3⟩,⟨0,2,2,2,3⟩,⟨0,2,1,2,4⟩,⟨0,2,1,2,4⟩,⟨0,2,0,2,5⟩,⟨0,2,0,2,5⟩,⟨0,3,0,0,6⟩]⟩
def word191 : List Nat := [0,1,2,3,4,2,3,4,1,1,3,2,2,4,4,3,1,2,2,3,3,4,4,1,4,1,4,1,3,4,4,1,3,1,4,3,1,4,4,4,1,4,4,4,4]
theorem fromWord191 : fromWord word191 = model191 := by decide
theorem check191 : (increments 10).all (good model191) = true := by decide

def models : List Model := [model6,model19,model23,model24,model48,model62,model63,model77,model108,model116,model131,model133,model139,model145,model146,model147,model157,model189,model191]

theorem all_checked : models.all (fun m => (increments 10).all (good m)) = true := by
  simp [models, check6, check19, check23, check24, check48, check62, check63, check77, check108, check116, check131, check133, check139, check145, check146, check147, check157, check189, check191]

/-- Sufficient finite data: the base word is one of the nineteen, and all ten
remaining deletions can meet their least/greatest multiplicity constraints. -/
theorem two_rare (m : Model) (hm : m ∈ models) (added : Counts) (sum : total added = 10)
    (compatible : necessary m added = true) : 2 ≤ rareCount (add m.base added) := by
  have perModel := List.all_eq_true.mp all_checked m hm
  have row := List.all_eq_true.mp perModel added (mem_increments added sum)
  simpa [good, compatible] using row


/-- Each old vertex receiving colour k is among the rows capable of receiving k. -/
private theorem count_permitted (xs : List (Counts × Nat)) (ok : Counts → Bool) (k : Nat)
    (legal : ∀ p ∈ xs, p.2 = k → ok p.1 = true) :
    (xs.filter (fun p => p.2 == k)).length ≤ ((xs.map Prod.fst).filter ok).length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have tail := ih (fun q hq eq => legal q (List.mem_cons_of_mem p hq) eq)
    by_cases eq : p.2 = k
    · have yes := legal p (by simp) eq
      simpa [List.filter_cons, eq, yes] using tail
    · by_cases yes : ok p.1 = true
      · simpa [List.filter_cons, eq, yes] using Nat.le_succ_of_le tail
      · simpa [List.filter_cons, eq, yes] using tail

/-- An actual assignment of the ten new edges certifies both independent
necessary conditions, including simultaneous capacity at each colour. -/
theorem assignment_necessary (m : Model) (added : Counts) (xs : List (Counts × Nat))
    (rows : m.rows = xs.map Prod.fst) (valid : ∀ p ∈ xs, p.2 ∈ colors)
    (occupancy : ∀ k ∈ colors, entry added k = (xs.filter (fun p => p.2 == k)).length)
    (deletions : ∀ p ∈ xs, extremes (deleted (add m.base added) p.1 p.2) ∈ allowed) :
    necessary m added = true := by
  have supports : ∀ p ∈ xs, permits (add m.base added) added p.1 p.2 = true := by
    intro p hp
    have member : p ∈ xs.filter (fun q => q.2 == p.2) := List.mem_filter.mpr ⟨hp, by simp⟩
    have pos : 0 < (xs.filter (fun q => q.2 == p.2)).length := by
      cases h : xs.filter (fun q => q.2 == p.2) with
      | nil => simp [h] at member
      | cons q qs => simp
    have tagPos : 0 < entry added p.2 := (occupancy p.2 (valid p hp)) ▸ pos
    simp [permits, tagPos, deletions p hp]
  unfold necessary
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro row hr
    rw [rows] at hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact List.any_eq_true.mpr ⟨p.2,valid p hp,supports p hp⟩
  · apply List.all_eq_true.mpr
    intro k hk
    apply decide_eq_true
    rw [rows, occupancy k hk]
    apply count_permitted
    intro p hp eq
    simpa [← eq] using supports p hp

theorem two_rare_of_assignment (m : Model) (hm : m ∈ models) (added : Counts)
    (sum : total added = 10) (xs : List (Counts × Nat))
    (rows : m.rows = xs.map Prod.fst) (valid : ∀ p ∈ xs, p.2 ∈ colors)
    (occupancy : ∀ k ∈ colors, entry added k = (xs.filter (fun p => p.2 == k)).length)
    (deletions : ∀ p ∈ xs, extremes (deleted (add m.base added) p.1 p.2) ∈ allowed) :
    2 ≤ rareCount (add m.base added) :=
  two_rare m hm added sum (assignment_necessary m added xs rows valid occupancy deletions)

end Erdos132.ElevenTemplateBudget
#print axioms Erdos132.ElevenTemplateBudget.mem_increments
#print axioms Erdos132.ElevenTemplateBudget.all_checked
#print axioms Erdos132.ElevenTemplateBudget.two_rare
#print axioms Erdos132.ElevenTemplateBudget.fromWord6
#print axioms Erdos132.ElevenTemplateBudget.check6
#print axioms Erdos132.ElevenTemplateBudget.fromWord19
#print axioms Erdos132.ElevenTemplateBudget.check19
#print axioms Erdos132.ElevenTemplateBudget.fromWord23
#print axioms Erdos132.ElevenTemplateBudget.check23
#print axioms Erdos132.ElevenTemplateBudget.fromWord24
#print axioms Erdos132.ElevenTemplateBudget.check24
#print axioms Erdos132.ElevenTemplateBudget.fromWord48
#print axioms Erdos132.ElevenTemplateBudget.check48
#print axioms Erdos132.ElevenTemplateBudget.fromWord62
#print axioms Erdos132.ElevenTemplateBudget.check62
#print axioms Erdos132.ElevenTemplateBudget.fromWord63
#print axioms Erdos132.ElevenTemplateBudget.check63
#print axioms Erdos132.ElevenTemplateBudget.fromWord77
#print axioms Erdos132.ElevenTemplateBudget.check77
#print axioms Erdos132.ElevenTemplateBudget.fromWord108
#print axioms Erdos132.ElevenTemplateBudget.check108
#print axioms Erdos132.ElevenTemplateBudget.fromWord116
#print axioms Erdos132.ElevenTemplateBudget.check116
#print axioms Erdos132.ElevenTemplateBudget.fromWord131
#print axioms Erdos132.ElevenTemplateBudget.check131
#print axioms Erdos132.ElevenTemplateBudget.fromWord133
#print axioms Erdos132.ElevenTemplateBudget.check133
#print axioms Erdos132.ElevenTemplateBudget.fromWord139
#print axioms Erdos132.ElevenTemplateBudget.check139
#print axioms Erdos132.ElevenTemplateBudget.fromWord145
#print axioms Erdos132.ElevenTemplateBudget.check145
#print axioms Erdos132.ElevenTemplateBudget.fromWord146
#print axioms Erdos132.ElevenTemplateBudget.check146
#print axioms Erdos132.ElevenTemplateBudget.fromWord147
#print axioms Erdos132.ElevenTemplateBudget.check147
#print axioms Erdos132.ElevenTemplateBudget.fromWord157
#print axioms Erdos132.ElevenTemplateBudget.check157
#print axioms Erdos132.ElevenTemplateBudget.fromWord189
#print axioms Erdos132.ElevenTemplateBudget.check189
#print axioms Erdos132.ElevenTemplateBudget.fromWord191
#print axioms Erdos132.ElevenTemplateBudget.check191

#print axioms Erdos132.ElevenTemplateBudget.assignment_necessary
#print axioms Erdos132.ElevenTemplateBudget.two_rare_of_assignment
