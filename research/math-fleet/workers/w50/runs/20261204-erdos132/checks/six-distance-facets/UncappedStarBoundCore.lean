module
prelude
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Range
public import Init.Data.Int.Basic
public import Init.Data.List.Count
public import Init.Omega
public import Init.Tactics

@[expose] public section
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos132.UncappedStarBound

/-- Exhaust all length-n words having at least k copies of the designated hue. -/
def words (h : Nat) : Nat → Nat → List (List Nat)
  | 0,k => if k=0 then [[]] else []
  | n+1,k => if n+1<k then [] else (List.range 5).flatMap fun a=>
      (words h n (if a=h then k-1 else k)).map (List.cons a)

theorem words_complete (h : Nat) (w : List Nat) (k : Nat)
    (bound : ∀a∈w,a<5) (enough : k≤w.count h) : w∈words h w.length k := by
  induction w generalizing k with
  | nil =>
    have zero : k=0 := by simpa using enough
    simp [words,zero]
  | cons a tail ih =>
    have room : ¬tail.length+1<k := by
      have size:=List.count_le_length (a:=h) (l:=a::tail)
      simp only [List.length_cons] at size
      omega
    simp only [List.length_cons,words,if_neg room]
    refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (bound a (by simp)),?_⟩
    apply List.mem_map.mpr
    refine ⟨tail,ih _ (fun y hy=>bound y (List.mem_cons_of_mem _ hy)) ?_,rfl⟩
    rcases Decidable.em (a=h) with hit|hit
    · subst a
      rw [if_pos (show h=h from rfl)]
      rw [List.count_cons_self] at enough
      omega
    · simpa only [if_neg hit,List.count_cons_of_ne hit] using enough

structure Witness where
  left : Nat
  right : Nat
  a : Nat
  b : Nat
  c : Nat

def edge (base star : List Nat) (a b : Nat) : Nat :=
  let lo:=min a b
  let hi:=max a b
  if hi=6 then star[lo]?.getD 5 else base[lo*(11-lo)/2+hi-lo-1]?.getD 5

/-- Two distinct centers with three distinct common neighbors of the specified hue. -/
def witnessed (base star : List Nat) (h : Nat) (w : Witness) : Bool :=
  [w.left,w.right,w.a,w.b,w.c].all (fun x=>decide (x<7)) &&
  decide [w.left,w.right,w.a,w.b,w.c].Nodup &&
  [w.a,w.b,w.c].all (fun x=>decide (edge base star w.left x=h ∧ edge base star w.right x=h))

def coversFive (base star : List Nat) : Bool :=
  (List.range 5).all (fun h=>(base++star).contains h)

def checked (base : List Nat) (wits : List Witness) : Bool :=
  (List.range 5).all fun h=>(words h 6 (14-base.count h)).all fun star=>
    !coversFive base star || wits.any (witnessed base star h)

theorem local_cap {base star : List Nat} {W : List Witness}
    (ok : checked base W=true) (six : star.length=6) (bound : ∀x∈star,x<5)
    (five : coversFive base star=true) (physical : ∀h,∀w∈W,witnessed base star h w=false)
    (h : Nat) (range : h<5) : (base++star).count h≤13 := by
  apply Decidable.byContradiction
  intro large
  have want : 14-base.count h≤star.count h := by rw [List.count_append] at large; omega
  have member:=words_complete h star _ bound want
  rw [six] at member
  have group:=List.all_eq_true.mp ok h (List.mem_range.mpr range)
  have answer:=List.all_eq_true.mp group star member
  simp only [five,Bool.not_true,Bool.false_or] at answer
  obtain ⟨w,inW,hit⟩:=List.any_eq_true.mp answer
  rw [physical h w inW] at hit
  cases hit
end Erdos132.UncappedStarBound
#print axioms Erdos132.UncappedStarBound.words_complete
#print axioms Erdos132.UncappedStarBound.local_cap
end

