prelude
import CapDepth

namespace Rule30CapCounts
open Rule30BlackWitness (Orbit Law)
open Rule30CapDepth (Covers depth LeftCone)

def total (f : Nat→Nat) : Nat→Nat
  | 0=>0
  | n+1=>total f n+f n

theorem congr_total (f g : Nat→Nat) (n : Nat) (eq:∀i,i<n→f i=g i) :
    total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i h=>eq i (by omega)),eq n (by omega)]

theorem total_add (f g : Nat→Nat) (n : Nat) :
    total (fun i=>f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (fun i=>f i+g i) n+(f n+g n)=(total f n+f n)+(total g n+g n)
    omega

private theorem total_zero (n : Nat) : total (fun _=>0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => change total (fun _=>0) n+0=0; omega

private theorem total_single (a n : Nat) :
    total (fun b=>if b=a then 1 else 0) n = if a<n then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total (fun b=>if b=a then 1 else 0) n+(if n=a then 1 else 0)=_
    rw [ih]
    by_cases lt:a<n <;> by_cases same:n=a <;> by_cases next:a<n+1 <;>
      simp [lt,same,next] <;> omega

def flag (K : Nat→Nat) (a t : Nat) := if a<t ∧ t≤a+K a then 1 else 0

private theorem flag_yes {K : Nat→Nat} {a t : Nat} (cov:Covers K a t) : flag K a t=1 :=
  if_pos cov

private theorem flag_no {K : Nat→Nat} {a t : Nat} (no:¬ Covers K a t) : flag K a t=0 :=
  if_neg no

def clip (K : Nat→Nat) (a n : Nat) := min (K a) (n-(a+1))

private theorem clip_step (K : Nat→Nat) (a n : Nat) :
    clip K a (n+1)=clip K a n+flag K a n := by
  unfold clip flag
  split <;> omega

def whiteValue (b : Bool) : Nat := if b then 0 else 1

theorem source_count (x : Orbit) (law : Law x) (cone : LeftCone x) (initial:x 0 0=true)
    (n : Nat) : total (fun a=>flag (depth x) a n) n=whiteValue (x n 0) := by
  cases hn:x n 0 with
  | false =>
    obtain ⟨a,cov,uniq⟩:=(Rule30CapDepth.white_partition x law cone initial n).1 hn
    have eq:=congr_total (fun b=>flag (depth x) b n) (fun b=>if b=a then 1 else 0) n
    have compare : total (fun b=>flag (depth x) b n) n=
        total (fun b=>if b=a then 1 else 0) n := by
      apply eq
      intro b _
      by_cases same:b=a
      · subst b
        rw [flag_yes cov,if_pos rfl]
      · rw [if_neg same]
        exact flag_no (fun h=>same (uniq b h))
    rw [compare,total_single,if_pos cov.1]
    rfl
  | true =>
    have compare : total (fun a=>flag (depth x) a n) n=total (fun _=>0) n := by
      apply congr_total
      intro a _
      apply flag_no
      intro cov
      have white:=Rule30CapDepth.cover_white x law cone a n cov
      exact Bool.noConfusion (hn.symm.trans white)
    rw [compare,total_zero]
    rfl

/-- Exact white prefix census by the clipped horizontal black depths on actual physical rows. -/
theorem finite_identity (x : Orbit) (law : Law x) (cone : LeftCone x) (initial:x 0 0=true)
    (n : Nat) : total (fun t=>whiteValue (x t 0)) n=total (fun a=>clip (depth x) a n) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let K:=depth x
    change total (fun t=>whiteValue (x t 0)) n+whiteValue (x n 0)=
        total (fun a=>clip K a (n+1)) n+clip K n (n+1)
    have zero : clip K n (n+1)=0 := by unfold clip; omega
    have split:=congr_total (fun a=>clip K a (n+1)) (fun a=>clip K a n+flag K a n) n
      (fun a _=>clip_step K a n)
    rw [zero,Nat.add_zero,split,total_add,source_count x law cone initial n,ih]

end Rule30CapCounts
#print axioms Rule30CapCounts.source_count
#print axioms Rule30CapCounts.finite_identity
