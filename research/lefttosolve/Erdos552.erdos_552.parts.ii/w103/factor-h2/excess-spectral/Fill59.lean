import Active59
import Packed59

/-! Fill the zero-contribution columns while preserving the given positive
support. The greedy removal of a matching support head avoids duplicates. -/
namespace Ramsey552.Fill59
open Rows59 Active59 Packed59

private def fromHead (f : Nat→List Nat→List (List Nat)) (hi : Nat) : List Nat→List (List Nat)
  | [] => []
  | r::rest => if r≤hi then (f r rest).map (r::·) else []

def fill : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0,extra,_,req => if extra=0 ∧ req=[] then [[]] else []
  | fuel+1,extra,hi,req =>
    if extra=0 ∧ req=[] then [[]] else
      fromHead (fun r rest=>fill fuel extra r rest) hi req ++
      (List.range (min extra hi+1)).flatMap (fun b=>
        if 3≤b ∧ req.head?≠some b then (fill fuel (extra-b) b req).map (b::·) else [])

private theorem sum_le {xs ys : List Nat} (s : xs.Sublist ys) : xs.sum≤ys.sum := by
  induction s with
  | slnil => simp
  | cons a _ ih => simp;omega
  | cons_cons a _ ih => simp;omega

theorem filled (fuel : Nat) {xs req : List Nat} {t hi extra : Nat}
    (part : Part t hi xs) (sub : req.Sublist xs) (budget : extra+req.sum=t)
    (length : xs.length≤fuel) : xs∈fill fuel extra hi req := by
  induction fuel generalizing xs req t hi extra with
  | zero =>
    cases part with
    | nil => have empty := List.sublist_nil.mp sub;subst req;simp at budget;simp [fill,budget]
    | cons _ _ _ => simp at length
  | succ fuel ih =>
    cases part with
    | nil => have empty := List.sublist_nil.mp sub;subst req;simp at budget;simp [fill,budget]
    | @cons b rest limit tail lower upper pt =>
      have short : tail.length≤fuel := by simpa using length
      have has : ¬(extra=0 ∧ req=[]) := by rintro ⟨rfl,rfl⟩;simp at budget;omega
      rw [fill,if_neg has,List.mem_append]
      by_cases head : req.head?=some b
      · left
        cases req with
        | nil => simp at head
        | cons r rs =>
          have e : r=b := by simpa using head
          subst r
          simp only [fromHead,if_pos upper,List.mem_map]
          refine ⟨tail,ih pt sub.of_cons_cons ?_ short,rfl⟩
          simp only [List.sum_cons] at budget;omega
      · right
        have later : req.Sublist tail := by
          rcases List.sublist_cons_iff.mp sub with h|⟨rs,rfl,_⟩
          · exact h
          · simp at head
        have lim := sum_le later
        rw [sum_part pt] at lim
        apply List.mem_flatMap.mpr
        refine ⟨b,List.mem_range.mpr (by omega),?_⟩
        rw [if_pos ⟨lower,head⟩]
        exact List.mem_map.mpr ⟨tail,ih pt later (by omega) short,rfl⟩

abbrev Cert := List (List Nat × Nat)

def positiveCover (a : Nat) (opts : List Move) (supports : List (List Nat)) : Bool :=
  (profilesWith a opts).all (fun ys=>supports.contains ys)

def fullCover (a : Nat) (supports : List (List Nat)) (catalog : Cert) : Bool :=
  supports.all (fun ys=>(fill 19 (59-a-ys.sum) a ys).all
    (fun tail=>catalog.any (fun p=>p.1==a::tail)))

def refused (catalog : Cert) : Bool :=
  catalog.all (fun p=>decide (p.2<p.1.length) && bad p.1 p.2)

private theorem valid_candidates (fuel : Nat) {xs : List Nat} {n hi : Nat}
    (outside : xs∈candidates fuel n hi) : Part n hi xs := by
  induction fuel generalizing xs n hi with
  | zero =>
    by_cases done : n=0
    · subst n;simp [candidates] at outside;subst xs;exact .nil hi
    · simp [candidates,done] at outside
  | succ fuel ih =>
    by_cases done : n=0
    · subst n;simp [candidates] at outside;subst xs;exact .nil hi
    · simp only [candidates,if_neg done,List.mem_flatMap] at outside
      obtain ⟨b,range,mem⟩ := outside
      have limit := List.mem_range.mp range
      by_cases min : 3≤b
      · rw [if_pos min] at mem
        obtain ⟨tail,t,rfl⟩ := List.mem_map.mp mem
        have e := Part.cons min (by omega : b≤hi) (ih t)
        rwa [Nat.add_sub_of_le (by omega : b≤n)] at e
      · simp [min] at mem

theorem verified (a : Nat) (hi : a≤59) (opts : List Move) (supports : List (List Nat)) (catalog : Cert)
    (options : moves a=opts) (pc : positiveCover a opts supports=true)
    (fc : fullCover a supports catalog=true) (rf : refused catalog=true) : testLargest a=true := by
  apply List.all_eq_true.mpr
  intro tail outside
  have part := valid_candidates 19 outside
  by_cases pass : rows (a::tail)=true
  · obtain ⟨ys,prof,sub⟩ := largest (by omega) part pass
    unfold profiles at prof;rw [options] at prof
    have listed := List.all_eq_true.mp pc ys prof
    have member : ys∈supports := by simpa using listed
    have rule := List.all_eq_true.mp fc ys member
    have le := sum_le sub
    rw [sum_part part] at le
    have item := filled 19 part sub (by omega : 59-a-ys.sum+ys.sum=59-a) (by
      have hb:=size_bound part;omega)
    have witness := List.all_eq_true.mp rule tail item
    obtain ⟨⟨list,i⟩,z,eq⟩ := List.any_eq_true.mp witness
    have e : list=a::tail := by simpa using eq
    subst list
    have badrow := List.all_eq_true.mp rf _ z
    have both : i<(a::tail).length ∧ bad (a::tail) i=true := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq] using badrow
    have no := reject (a::tail) i both.1 both.2
    simp_all
  · simp_all

#print axioms filled
#print axioms verified
end Ramsey552.Fill59
