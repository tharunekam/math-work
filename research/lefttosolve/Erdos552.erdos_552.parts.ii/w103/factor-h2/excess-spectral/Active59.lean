import Rows59

/-! Enumerate just the positive entries of the largest equitable quotient
row. A source partition can have arbitrary other zero-contribution columns. -/
namespace Ramsey552.Active59
open Rows59

structure Move where
  size : Nat
  degree : Nat
  moment : Nat
deriving DecidableEq, Repr, BEq

def moves (a : Nat) : List Move := (List.range (a+1)).flatMap (fun b=>
  (List.range 9).filterMap (fun x=>if 3≤b ∧ 0<x ∧ allowed a b false x=true
    then some ⟨b,x,x*(a*x/b)⟩ else none))

private theorem in_moves {a b x : Nat} (min : 3≤b) (max : b≤a) (positive : 0<x)
    (small : x≤8) (ok : allowed a b false x=true) :
    (⟨b,x,x*(a*x/b)⟩:Move)∈moves a := by
  unfold moves;apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨x,List.mem_range.mpr (by omega),by simp [min,positive,ok]⟩

def active : Nat → List Move → Nat → Nat → Nat → Nat → List (List Nat)
  | 0,_,_,_,d,m => if d=0 ∧ m=0 then [[]] else []
  | fuel+1,opts,hi,budget,d,m =>
    if d=0 then (if m=0 then [[]] else []) else
      opts.flatMap (fun v=>if v.size≤hi ∧ v.size≤budget ∧ v.degree≤d ∧ v.moment≤m then
        (active fuel opts v.size (budget-v.size) (d-v.degree) (m-v.moment)).map (v.size::·)
        else [])

theorem sum_part {t hi : Nat} {xs : List Nat} (h : Part t hi xs) : xs.sum=t := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

private theorem loosen {t a b : Nat} {xs : List Nat} (h : Part t a xs) (ab : a≤b) : Part t b xs := by
  cases h with
  | nil => exact .nil _
  | cons min max tail => exact .cons min (by omega) tail

private theorem empty_active (fuel : Nat) (opts : List Move) (hi budget : Nat) :
    []∈active fuel opts hi budget 0 0 := by cases fuel <;> simp [active]

/-- A valid largest row has a positive support from the pruned generator. -/
theorem support (a : Nat) (xs : List Nat) {d m hi t : Nat}
    (rc : RowChoice a (xs.map (fun b=>(b,false))) d m) (part : Part t hi xs)
    (fuel budget : Nat) (cap : hi≤a) (room : t≤budget) (depth : d≤fuel) (small : d≤8) :
    ∃ys∈active fuel (moves a) hi budget d m,ys.Sublist xs := by
  induction xs generalizing d m hi t fuel budget with
  | nil =>
    cases rc
    exact ⟨[],empty_active _ _ _ _,List.Sublist.slnil⟩
  | cons b xs ih =>
    cases part with
    | @cons _ rest _ _ lower upper tail =>
      cases rc with
      | @cons _ _ _ x d m ok rc =>
        by_cases zero : x=0
        · subst x;simp only [Nat.zero_add,Nat.zero_mul] at room depth small ⊢
          obtain ⟨ys,hy,sub⟩ := ih rc (loosen tail upper) fuel budget cap (by omega) depth small
          exact ⟨ys,hy,sub.cons b⟩
        · cases fuel with
          | zero => omega
          | succ fuel =>
            let v : Move := ⟨b,x,x*(a*x/b)⟩
            have mem : v∈moves a := in_moves lower (by omega) (by omega) (by omega) ok
            obtain ⟨ys,out,sub⟩ := ih rc tail fuel (budget-b) (by omega) (by omega) (by omega) (by omega)
            refine ⟨b::ys,?_,sub.cons_cons b⟩
            rw [active,if_neg (by omega)]
            apply List.mem_flatMap.mpr
            refine ⟨v,mem,?_⟩
            have yes : v.size≤hi ∧ v.size≤budget ∧ v.degree≤x+d ∧ v.moment≤x*(a*x/b)+m := by
              dsimp [v];omega
            rw [if_pos yes]
            apply List.mem_map.mpr
            refine ⟨ys,?_,rfl⟩
            simpa [v] using out

def profilesWith (a : Nat) (opts : List Move) : List (List Nat) :=
  (List.range 9).flatMap (fun x=>
    if allowed a a true x ∧ x*(a*x/a)≤a+5 then
      active 8 opts a (59-a) (8-x) (a+5-x*(a*x/a))
    else [])

def profiles (a : Nat) := profilesWith a (moves a)

private theorem mark_tail (xs : List Nat) (idx : Nat) (pos : 0<idx) :
    (xs.zipIdx idx).map (fun t=>(t.1,t.2==0))=xs.map (fun b=>(b,false)) := by
  induction xs generalizing idx with
  | nil => rfl
  | cons a xs ih => simp [List.zipIdx_cons,show idx≠0 by omega,ih (idx+1) (by omega)]

theorem largest {a t : Nat} {xs : List Nat} (total : a+t=59) (part : Part t a xs)
    (pass : rows (a::xs)=true) : ∃ys∈profiles a,ys.Sublist xs := by
  have head := List.all_eq_true.mp pass (a,0) (by simp [List.zipIdx_cons])
  change row a (mark (a::xs) 0) 8 (a+5)=true at head
  have shape : mark (a::xs) 0=(a,true)::xs.map (fun b=>(b,false)) := by
    simp [mark,List.zipIdx_cons,mark_tail xs 1 (by decide)]
  rw [shape,row_exact] at head
  generalize ed : 8 = dd at head
  generalize em : a+5 = mm at head
  cases head with
  | @cons _ _ _ x d m ok rc =>
    obtain ⟨ys,found,sub⟩ := support a xs rc part 8 (59-a) (by omega) (by omega) (by omega) (by omega)
    refine ⟨ys,List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),?_⟩,sub⟩
    simp only [ok,true_and,if_pos (by omega : x*(a*x/a)≤a+5)]
    have ed' : 8-x=d := by omega
    have em' : a+5-x*(a*x/a)=m := by omega
    simpa only [ed',em'] using found

#print axioms largest
end Ramsey552.Active59
