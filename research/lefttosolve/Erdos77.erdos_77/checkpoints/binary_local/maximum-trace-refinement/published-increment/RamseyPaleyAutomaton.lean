prelude
import RamseyPaleyListQuotient
import Init.Data.List.Pairwise
import Init.Data.List.Nat.Range

namespace Erdos77PaleyAutomaton

open Erdos77PaleyBase Erdos77PaleyCompression Erdos77PaleyQuotient

abbrev State := Fin 6
abbrev Letter := Fin 7
abbrev Move := Letter × State

/-- State 5 starts a fresh pair. A state below 5 remembers the previous pentagon letter. -/
def moves (q : State) : List Move :=
  if q = 5 then [(5,5),(6,5),(0,0),(1,1),(2,2),(3,3),(4,4)]
  else [(5,q),(6,q),(⟨(2*q.val)%5,by omega⟩,5)]

def finalState (q : State) : Bool := q==5 || q==0 || q==2

def free (s : Nat) (q : State) : List (List Letter) :=
  match s with
  | 0 => if finalState q then [[]] else []
  | s+1 => (moves q).flatMap (fun t => (free s t.2).map (List.cons t.1))

private def linked (q r : State) : Bool := q==r ||
  (q.val<5 && r.val<5 && smallHit q.val r.val)

private theorem final_link : ∀ q r : State, linked q r = true →
    finalState q = true → finalState r = true → q=r := by decide +kernel

set_option maxRecDepth 65536 in
private theorem steps : ∀ q r : State, linked q r = true →
    (moves q).all (fun a => (moves r).all (fun b =>
      !(smallHit a.1.val b.1.val) ||
      (linked a.2 b.2 && (!(a.2==b.2) || (q==r && a.1==b.1))))) = true := by decide +kernel

private theorem step {q r : State} {a b : Move} (hqr : linked q r = true)
    (ha : a ∈ moves q) (hb : b ∈ moves r) (hh : smallHit a.1.val b.1.val = true) :
    linked a.2 b.2 = true ∧ (a.2=b.2 → q=r ∧ a.1=b.1) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (steps q r hqr) a ha) b hb
  simp [hh] at h
  exact ⟨h.1, fun eq => h.2.elim (fun hn => (hn eq).elim) id⟩

def compatible : List Letter → List Letter → Prop
  | [], [] => True
  | a::x, b::y => smallHit a.val b.val = true ∧ compatible x y
  | _, _ => False

private theorem separated (n : Nat) {q r : State} (hqr : linked q r = true)
    {x y : List Letter} (hx : x∈free n q) (hy : y∈free n r) (hxy : compatible x y) :
    q=r ∧ x=y := by
  induction n generalizing q r x y with
  | zero =>
    by_cases a : finalState q = true <;> by_cases b : finalState r = true <;>
      simp_all [free]
    exact final_link q r hqr a b
  | succ n ih =>
    obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    obtain ⟨h1,h2⟩ := hxy
    obtain ⟨hlink,back⟩ := step hqr ha hb h1
    obtain ⟨eq,tail⟩ := ih hlink hu hv h2
    obtain ⟨qr,head⟩ := back eq
    exact ⟨qr,by rw [head,tail]⟩

private theorem moves_unique : ∀ q : State, (moves q).Pairwise (fun a b => a.1≠b.1) := by
  decide +kernel

private theorem unique (n : Nat) (q : State) : (free n q).Nodup := by
  induction n generalizing q with
  | zero => by_cases h : finalState q=true <;> simp [free,h]
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact (ih a.2).imp (fun h he => h (List.cons.inj he).2)
    · apply (moves_unique q).imp
      intro a b h u hu v hv eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
      exact h (List.cons.inj eq).1

private theorem word_length (n : Nat) {q : State} {w : List Letter} (hw : w∈free n q) :
    w.length=n := by
  induction n generalizing q w with
  | zero => cases e : finalState q <;> simp_all [free]
  | succ n ih =>
    obtain ⟨a,_,hx⟩ := List.mem_flatMap.mp hw
    obtain ⟨x,him,rfl⟩ := List.mem_map.mp hx
    simp [ih him]

def actual (x : List Letter) := x.map (fun i => point i.val)

def collide : List Nat → List Nat → Prop
  | [], [] => True
  | x::u,y::v => hit x y=true ∧ collide u v
  | _, _ => False

private theorem compatible_actual (x y : List Letter) : collide (actual x) (actual y) → compatible x y := by
  induction x generalizing y with
  | nil => cases y <;> exact id
  | cons a x ih =>
    cases y with
    | nil => exact id
    | cons b y =>
      rintro ⟨h,rest⟩
      refine ⟨?_,ih y rest⟩
      rw [← section_exact _ _ (List.mem_range.mpr a.isLt) (List.mem_range.mpr b.isLt)]
      exact h

private theorem actual_injective : Function.Injective actual := by
  intro x y eq
  induction x generalizing y with
  | nil => cases y <;> simp_all [actual]
  | cons a x ih =>
    cases y with
    | nil => simp [actual] at eq
    | cons b y =>
      obtain ⟨h1,h2⟩ := List.cons.inj eq
      have h : a=b := Fin.ext ((valid_section a).2.symm.trans ((congrArg project h1).trans (valid_section b).2))
      rw [h,ih h2]

def actualCode (n : Nat) := (free n 5).map actual

theorem actual_separation (n : Nat) : (actualCode n).Nodup ∧
    (∀ x ∈ actualCode n, x.length=n ∧ ∀ a∈x, a∈outside) ∧
    (∀ x∈actualCode n, ∀ y∈actualCode n, collide x y → x=y) := by
  refine ⟨List.pairwise_map.mpr ((unique n 5).imp (fun h he => h (actual_injective he))), ?_, ?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    refine ⟨by simpa [actual] using word_length n hu, ?_⟩
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact (valid_section i).1
  · intro x hx y hy h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact congrArg actual (separated n (q:=5) (r:=5) (by decide) hu hv (compatible_actual u v h)).2

def count (n : Nat) := (actualCode n).length

private theorem start (n : Nat) : (free (n+1) 5).length = 2*(free n 5).length +
    (free n 0).length + (free n 1).length + (free n 2).length + (free n 3).length + (free n 4).length := by
  simp [free,moves,List.length_append]
  omega

private theorem pending (n : Nat) (q : State) (h : q≠5) :
    (free (n+1) q).length = 2*(free n q).length + (free n 5).length := by
  simp [free,moves,h,List.length_append]
  omega

/-- The explicit ordinary list-one actual code has sizes 1,4,17,72,305,... . -/
theorem counts : count 0=1 ∧ count 1=4 ∧ ∀ n, count (n+2)=4*count (n+1)+count n := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro n
  simp only [count,actualCode,List.length_map]
  have h := start n
  rw [start (n+1),pending n 0 (by decide),pending n 1 (by decide),pending n 2 (by decide),
    pending n 3 (by decide),pending n 4 (by decide)]
  omega

end Erdos77PaleyAutomaton
#print axioms Erdos77PaleyAutomaton.actual_separation
#print axioms Erdos77PaleyAutomaton.counts
