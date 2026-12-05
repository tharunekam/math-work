import MeetInMiddle

namespace MO515077.HallNine

open OppositeParity MeetInMiddle

/-- Coordinates of actual signed right products modulo nine. -/
structure Mat where
  a : Fin 9
  b : Fin 9
  c : Fin 9
  d : Fin 9
  deriving DecidableEq

inductive Letter where
  | s | si | t | ti
  deriving DecidableEq

def step : Letter → Mat → Mat
  | .s,  ⟨a,b,c,d⟩ => ⟨b,-a,d,-c⟩
  | .si, ⟨a,b,c,d⟩ => ⟨-b,a,-d,c⟩
  | .t,  ⟨a,b,c,d⟩ => ⟨a,a+b,c,c+d⟩
  | .ti, ⟨a,b,c,d⟩ => ⟨a,b-a,c,d-c⟩

def inv : Letter → Letter
  | .s => .si
  | .si => .s
  | .t => .ti
  | .ti => .t

private theorem negneg : ∀ x : Fin 9, -(-x) = x := by decide
private theorem subadd : ∀ x y : Fin 9, x+(y-x) = y := by decide
private theorem addsub : ∀ x y : Fin 9, (x+y)-x = y := by decide

theorem undo (j : Letter) (q : Mat) : step (inv j) (step j q) = q := by
  cases q
  cases j <;> simp [step,inv,negneg,subadd,addsub]

def nbr (q : Mat) : List Mat := [step .s q,step .si q,step .t q,step .ti q]

theorem mem_nbr (j : Letter) (q : Mat) : step j q ∈ nbr q := by
  cases j <;> simp [nbr]

theorem symmetric {q z : Mat} (h : z ∈ nbr q) : q ∈ nbr z := by
  simp only [nbr,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h
  all_goals subst z
  · simpa only [undo] using mem_nbr (inv .s) (step .s q)
  · simpa only [undo] using mem_nbr (inv .si) (step .si q)
  · simpa only [undo] using mem_nbr (inv .t) (step .t q)
  · simpa only [undo] using mem_nbr (inv .ti) (step .ti q)

def one : Mat := ⟨1,0,0,1⟩

def run (q : Mat) : List Letter → Mat
  | [] => q
  | j::js => run (step j q) js

abbrev Walk := Word (fun a b : Mat => b ∈ nbr a)

theorem spelled (q : Mat) (w : List Letter) : Walk q (run q w) w.length := by
  induction w generalizing q with
  | nil => exact Word.empty
  | cons j js ih =>
    have a := Word.extend (Word.empty (E := fun x y : Mat => y ∈ nbr x) (root := q)) (mem_nbr j q)
    simpa only [run,List.length_cons,Nat.zero_add,Nat.one_add] using join a (ih (step j q))

abbrev At (q : Mat) (d : Nat) := Walk one q d ∧ ∀ k, k < d → ¬ Walk one q k

set_option maxRecDepth 64000
set_option maxHeartbeats 0

def x₁ : Mat := ⟨1,3,4,4⟩
def x₂ : Mat := ⟨2,8,0,5⟩
def x₃ : Mat := ⟨7,1,0,4⟩
def y₁ : Mat := ⟨1,2,4,0⟩
def y₂ : Mat := ⟨8,7,5,0⟩
def z₁ : Mat := ⟨3,8,4,5⟩
def z₂ : Mat := ⟨6,1,5,4⟩
def z₃ : Mat := ⟨1,4,4,8⟩
def z₄ : Mat := ⟨2,1,0,5⟩
def z₅ : Mat := ⟨2,6,0,5⟩
def z₆ : Mat := ⟨7,8,0,4⟩
def z₇ : Mat := ⟨7,3,0,4⟩

def inRows (rows : Array Nat) (q : Mat) : Bool :=
  ((rows[q.a.val*9+q.b.val]?).getD 0).testBit (q.c.val*9+q.d.val)

def color3 := inRows #[
  0,1846445294802031278555136,0,0,0,0,0,0,200192,
  9444732965739290428418,4722366482869645213698,1208925819614629174706178,2,0,0,2,131074,514,
  0,4722366482869645213696,0,0,0,0,0,0,512,
  0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,
  0,4722366482869645213696,0,0,0,0,0,0,512,
  1208925819614629174837504,4722366482869645213952,9444732965739290427392,0,0,0,0,1024,768]

def color4 := inRows #[
  0,2186455681568645733941248,0,0,0,0,0,0,237056,
  9463179709813000504322,4722366482869645215746,1208925819614629174706178,604462909807314587353090,2,2,65538,131074,18889465931478580855298,
  0,4722366482869645214720,0,1208925819614629174706176,0,0,131072,0,9444732965739290427904,
  0,4722366482869645213696,0,0,0,0,0,0,512,
  0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,
  0,4722366482869645213696,0,0,0,0,0,0,512,
  0,4722366482869645344768,0,9444732965739290427392,0,0,1024,0,1208925819614629174706688,
  1211287002856064064553216,4722366482869645279488,9444732965739290427648,18889465931478580854784,0,0,2048,1280,604462909807314587353856]


theorem certify (f : Mat → Bool) (q : Mat) (k : Nat) (center : f q = true)
    (hs : allPaths nbr f (step .s q) k = true)
    (hi : allPaths nbr f (step .si q) k = true)
    (ht : allPaths nbr f (step .t q) k = true)
    (hm : allPaths nbr f (step .ti q) k = true) : allPaths nbr f q (k+1) = true := by
  simp only [allPaths,nbr,List.all_cons,List.all_nil,center,hs,hi,ht,hm,Bool.and_self]

#print axioms certify
end MO515077.HallNine
