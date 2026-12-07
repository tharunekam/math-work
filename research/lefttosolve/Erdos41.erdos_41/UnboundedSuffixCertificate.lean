module
prelude
public import SuffixPareto
public import FiniteSupportCubicSearch

@[expose] public section
namespace Erdos41.UnboundedSuffixCertificate
open SuffixPareto

def bound : List Nat → Nat
  | [] => 0
  | a::s => max a (bound s)

theorem le_bound (s : List Nat) (a : Nat) (h : a∈s) : a≤bound s := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons b s ih =>
    rcases List.mem_cons.mp h with rfl|hs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hs) (Nat.le_max_right _ _)

private theorem dominated (v s : List Nat) (c : Nat) (same : v.length=s.length)
    (small : ∀ z∈v,z≤c) (large : ∀ z∈s,c≤z) : Below v s := by
  induction v generalizing s with
  | nil =>
    cases s with
    | nil => trivial
    | cons x s => simp at same
  | cons a v ih =>
    cases s with
    | nil => simp at same
    | cons x s =>
      refine ⟨Nat.le_trans (small a List.mem_cons_self) (large x List.mem_cons_self),?_⟩
      have len : v.length=s.length := by
        simp only [List.length_cons] at same
        omega
      apply ih s len
      · exact fun z hz => small z (List.mem_cons_of_mem a hz)
      · exact fun z hz => large z (List.mem_cons_of_mem x hz)

def drop (faces : List (List Nat)) (x : Nat) : List (List Nat) :=
  faces.flatMap (fun f => match f with
    | [] => []
    | a::s => if a≤x then [s] else [])

theorem lift_mem (faces : List (List Nat)) (x : Nat) (s : List Nat) (h : s∈drop faces x) :
    ∃ a,a::s∈faces ∧ a≤x := by
  obtain ⟨f,hf,member⟩ := List.mem_flatMap.mp h
  cases f with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons a t =>
    by_cases le : a≤x
    · have same : s=t := by simpa [le] using member
      subst s
      exact ⟨a,hf,le⟩
    · simp [le] at member

def check : Nat → Nat → List Nat → List (List Nat) → Bool
  | 0,_,_,faces => decide ([]∈faces)
  | _+1,_,_,[] => false
  | k+1,M,row,f::fs =>
    let pool := (List.range (bound f)).filter (fun x => decide (M<x))
    decide (f.length=k+1) &&
      (FiniteSupportCubicSearch.active row pool).all
        (fun x => check k x (x::row) (drop (f::fs) x))

/-- If the finite certificate accepts, every increasing B3 suffix of the
displayed rank dominates one of its listed faces, with no bound on its sites. -/
theorem covers {P : Nat → Prop} (B : PrefixTransplant.B3 P) (s : List Nat)
    (inc : s.Pairwise (· < ·)) (points : ∀ z∈s,P z) (M : Nat) (row : List Nat)
    (inside : ∀ z∈row,P z) (bounded : ∀ z∈row,z≤M) (above : ∀ z∈s,M<z)
    (faces : List (List Nat)) (cert : check s.length M row faces=true) :
    ∃ f∈faces,Below f s := by
  induction s generalizing M row faces with
  | nil =>
    have h : ([] : List Nat)∈faces := of_decide_eq_true cert
    exact ⟨[],h,True.intro⟩
  | cons x xs ih =>
    cases faces with
    | nil => simp [check] at cert
    | cons f fs =>
      simp only [List.length_cons,check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
      obtain ⟨size,child⟩ := cert
      obtain ⟨after,subinc⟩ := List.pairwise_cons.mp inc
      have high := above x List.mem_cons_self
      have xt := points x List.mem_cons_self
      by_cases far : bound f≤x
      · refine ⟨f,List.mem_cons_self,dominated f (x::xs) (bound f) size (le_bound f) ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact far
        · exact Nat.le_trans far (Nat.le_of_lt (after z h))
      · let pool := (List.range (bound f)).filter (fun z => decide (M<z))
        have hpool : x∈pool :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true high⟩
        have free : x∉row := fun hx => Nat.not_le_of_gt high (bounded x hx)
        have option := FiniteSupportCubicSearch.visible B row pool inside x hpool free xt
        have old : ∀ z∈x::row,P z := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl|h
          · exact xt
          · exact inside z h
        have small : ∀ z∈x::row,z≤x := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl|h
          · exact Nat.le_refl _
          · exact Nat.le_trans (bounded z h) (Nat.le_of_lt high)
        obtain ⟨t,ht,ts⟩ := ih subinc (fun z hz => points z (List.mem_cons_of_mem x hz))
          x (x::row) old small after (drop (f::fs) x) (child x option)
        obtain ⟨a,ha,ax⟩ := lift_mem (f::fs) x t ht
        exact ⟨a::t,ha,ax,ts⟩

end Erdos41.UnboundedSuffixCertificate
#print axioms Erdos41.UnboundedSuffixCertificate.lift_mem
#print axioms Erdos41.UnboundedSuffixCertificate.covers
