prelude
import RamseyHashConditional
import Init.Data.List.Nat.Pairwise
import Init.Data.List.Pairwise
import Init.Data.List.FinRange

namespace Erdos77HashConditional

structure Word (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
deriving DecidableEq

def Word.rows {α : Type} (t : Word α) : List α := [t.a,t.b,t.c,t.d,t.e]

def Word.colors {α : Type} (t : Word α) (col : α → Symbol) : Word Symbol :=
  ⟨col t.a,col t.b,col t.c,col t.d,col t.e⟩

def words {α : Type} (L : List α) : List (Word α) :=
  L.flatMap fun a => L.flatMap fun b => L.flatMap fun c =>
    L.flatMap fun d => L.map fun e => ⟨a,b,c,d,e⟩

def perms : List (Word Symbol) :=
  [
    ⟨0,1,2,3,4⟩,
    ⟨0,1,2,4,3⟩,
    ⟨0,1,3,2,4⟩,
    ⟨0,1,3,4,2⟩,
    ⟨0,1,4,2,3⟩,
    ⟨0,1,4,3,2⟩,
    ⟨0,2,1,3,4⟩,
    ⟨0,2,1,4,3⟩,
    ⟨0,2,3,1,4⟩,
    ⟨0,2,3,4,1⟩,
    ⟨0,2,4,1,3⟩,
    ⟨0,2,4,3,1⟩,
    ⟨0,3,1,2,4⟩,
    ⟨0,3,1,4,2⟩,
    ⟨0,3,2,1,4⟩,
    ⟨0,3,2,4,1⟩,
    ⟨0,3,4,1,2⟩,
    ⟨0,3,4,2,1⟩,
    ⟨0,4,1,2,3⟩,
    ⟨0,4,1,3,2⟩,
    ⟨0,4,2,1,3⟩,
    ⟨0,4,2,3,1⟩,
    ⟨0,4,3,1,2⟩,
    ⟨0,4,3,2,1⟩,
    ⟨1,0,2,3,4⟩,
    ⟨1,0,2,4,3⟩,
    ⟨1,0,3,2,4⟩,
    ⟨1,0,3,4,2⟩,
    ⟨1,0,4,2,3⟩,
    ⟨1,0,4,3,2⟩,
    ⟨1,2,0,3,4⟩,
    ⟨1,2,0,4,3⟩,
    ⟨1,2,3,0,4⟩,
    ⟨1,2,3,4,0⟩,
    ⟨1,2,4,0,3⟩,
    ⟨1,2,4,3,0⟩,
    ⟨1,3,0,2,4⟩,
    ⟨1,3,0,4,2⟩,
    ⟨1,3,2,0,4⟩,
    ⟨1,3,2,4,0⟩,
    ⟨1,3,4,0,2⟩,
    ⟨1,3,4,2,0⟩,
    ⟨1,4,0,2,3⟩,
    ⟨1,4,0,3,2⟩,
    ⟨1,4,2,0,3⟩,
    ⟨1,4,2,3,0⟩,
    ⟨1,4,3,0,2⟩,
    ⟨1,4,3,2,0⟩,
    ⟨2,0,1,3,4⟩,
    ⟨2,0,1,4,3⟩,
    ⟨2,0,3,1,4⟩,
    ⟨2,0,3,4,1⟩,
    ⟨2,0,4,1,3⟩,
    ⟨2,0,4,3,1⟩,
    ⟨2,1,0,3,4⟩,
    ⟨2,1,0,4,3⟩,
    ⟨2,1,3,0,4⟩,
    ⟨2,1,3,4,0⟩,
    ⟨2,1,4,0,3⟩,
    ⟨2,1,4,3,0⟩,
    ⟨2,3,0,1,4⟩,
    ⟨2,3,0,4,1⟩,
    ⟨2,3,1,0,4⟩,
    ⟨2,3,1,4,0⟩,
    ⟨2,3,4,0,1⟩,
    ⟨2,3,4,1,0⟩,
    ⟨2,4,0,1,3⟩,
    ⟨2,4,0,3,1⟩,
    ⟨2,4,1,0,3⟩,
    ⟨2,4,1,3,0⟩,
    ⟨2,4,3,0,1⟩,
    ⟨2,4,3,1,0⟩,
    ⟨3,0,1,2,4⟩,
    ⟨3,0,1,4,2⟩,
    ⟨3,0,2,1,4⟩,
    ⟨3,0,2,4,1⟩,
    ⟨3,0,4,1,2⟩,
    ⟨3,0,4,2,1⟩,
    ⟨3,1,0,2,4⟩,
    ⟨3,1,0,4,2⟩,
    ⟨3,1,2,0,4⟩,
    ⟨3,1,2,4,0⟩,
    ⟨3,1,4,0,2⟩,
    ⟨3,1,4,2,0⟩,
    ⟨3,2,0,1,4⟩,
    ⟨3,2,0,4,1⟩,
    ⟨3,2,1,0,4⟩,
    ⟨3,2,1,4,0⟩,
    ⟨3,2,4,0,1⟩,
    ⟨3,2,4,1,0⟩,
    ⟨3,4,0,1,2⟩,
    ⟨3,4,0,2,1⟩,
    ⟨3,4,1,0,2⟩,
    ⟨3,4,1,2,0⟩,
    ⟨3,4,2,0,1⟩,
    ⟨3,4,2,1,0⟩,
    ⟨4,0,1,2,3⟩,
    ⟨4,0,1,3,2⟩,
    ⟨4,0,2,1,3⟩,
    ⟨4,0,2,3,1⟩,
    ⟨4,0,3,1,2⟩,
    ⟨4,0,3,2,1⟩,
    ⟨4,1,0,2,3⟩,
    ⟨4,1,0,3,2⟩,
    ⟨4,1,2,0,3⟩,
    ⟨4,1,2,3,0⟩,
    ⟨4,1,3,0,2⟩,
    ⟨4,1,3,2,0⟩,
    ⟨4,2,0,1,3⟩,
    ⟨4,2,0,3,1⟩,
    ⟨4,2,1,0,3⟩,
    ⟨4,2,1,3,0⟩,
    ⟨4,2,3,0,1⟩,
    ⟨4,2,3,1,0⟩,
    ⟨4,3,0,1,2⟩,
    ⟨4,3,0,2,1⟩,
    ⟨4,3,1,0,2⟩,
    ⟨4,3,1,2,0⟩,
    ⟨4,3,2,0,1⟩,
    ⟨4,3,2,1,0⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem perms_info : perms.length = 120 ∧ perms.Nodup ∧
    (∀ p ∈ perms, ∀ z : Symbol, z ∈ p.rows) := by
  decide +kernel

def cylinder {α : Type} (t : Word α) (p : Word Symbol) : List (α × Symbol) :=
  [(t.a,p.a),(t.b,p.b),(t.c,p.c),(t.d,p.d),(t.e,p.e)]

def events {α : Type} (ts : List (Word α)) : List (List (α × Symbol)) :=
  ts.flatMap fun t => perms.map (cylinder t)

private theorem score_append {α : Type} (col : α → Option Symbol) (xs ys : List (List (α × Symbol))) :
    score col (xs ++ ys) = score col xs + score col ys := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih => simp only [List.cons_append,score,ih,Nat.add_assoc]

private theorem blank_word {α : Type} (t : Word α) (ps : List (Word Symbol)) :
    score (fun _ => none) (ps.map (cylinder t)) = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [score, cylinder, weight, factor, ih, Nat.add_comm]

private theorem blank_events {α : Type} (ts : List (Word α)) :
    score (fun _ => none) (events ts) = 120 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change score _ (perms.map (cylinder t) ++ events ts) = _
    rw [score_append,blank_word,perms_info.1,ih,List.length_cons,Nat.mul_add]
    omega

private theorem full_weight {α : Type} (col : α → Symbol) (t : Word α) (p : Word Symbol) :
    weight (fun x => some (col x)) (cylinder t p) = if t.colors col = p then 3125 else 0 := by
  cases t with
  | mk a b c d e =>
    cases p with
    | mk v w x y z =>
      by_cases ha : col a = v <;> by_cases hb : col b = w <;> by_cases hc : col c = x <;>
        by_cases hd : col d = y <;> by_cases he : col e = z <;>
        simp [weight,cylinder,Word.colors,factor,ha,hb,hc,hd,he]

private theorem full_word {α : Type} (col : α → Symbol) (t : Word α) (ps : List (Word Symbol))
    (unique : ps.Nodup) : score (fun x => some (col x)) (ps.map (cylinder t)) =
      if t.colors col ∈ ps then 3125 else 0 := by
  induction ps with
  | nil => simp [score]
  | cons p ps ih =>
    have hp := List.nodup_cons.mp unique
    rw [List.map_cons,score,full_weight,ih hp.2]
    by_cases e : t.colors col = p
    · simp [e,hp.1]
    · simp [e]

def missed {α : Type} (col : α → Symbol) (ts : List (Word α)) :=
  ts.filter fun t => decide (t.colors col ∉ perms)

private theorem full_events {α : Type} (col : α → Symbol) (ts : List (Word α)) :
    score (fun x => some (col x)) (events ts) + 3125 * (missed col ts).length =
      3125 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change score _ (perms.map (cylinder t) ++ events ts) + 3125 * (missed col (t :: ts)).length = _
    rw [score_append,full_word col t perms perms_info.2.1,List.length_cons,Nat.mul_add]
    by_cases ht : t.colors col ∈ perms
    · simp only [if_pos ht]
      simp [missed,ht] at ih ⊢
      omega
    · simp only [if_neg ht]
      simp [missed,ht] at ih ⊢
      omega

/-- Greedy conditional expectation supplies one full hash column hitting at
least 24/625 of any multiset of five distinct rows. -/
theorem column_covers {m : Nat} (ts : List (Word (Fin m)))
    (distinct : ∀ t ∈ ts, t.rows.Nodup) :
    ∃ col : Fin m → Symbol, 625 * (missed col ts).length ≤ 601 * ts.length := by
  have hdist : ∀ ps ∈ events ts, (ps.map Prod.fst).Nodup := by
    intro ps hp
    rcases List.mem_flatMap.mp hp with ⟨t,ht,hp⟩
    rcases List.mem_map.mp hp with ⟨p,_,rfl⟩
    exact distinct t ht
  obtain ⟨next,large,_,done'⟩ := complete_above (events ts) hdist (List.finRange m) (fun _ => none)
  let col := fun x => (next x).getD 0
  have agree : next = fun x => some (col x) := by
    funext x
    have h := done' x (List.mem_finRange x)
    cases hx : next x with
    | none => simp [hx] at h
    | some v => simp [col,hx]
  rw [blank_events,agree] at large
  exact ⟨col,by have h := full_events col ts; omega⟩

end Erdos77HashConditional

#print axioms Erdos77HashConditional.perms_info
#print axioms Erdos77HashConditional.column_covers
