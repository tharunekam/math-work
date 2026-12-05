prelude
import Init.Data.List.Lemmas
import Init.Data.List.Pairwise
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Div.Basic
import Init.Tactics

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

noncomputable section
namespace MO460505.Ambient


def codes : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (fun y => 134*x+y) ++ codes xs

def increasingAfter (prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (prev < x) && increasingAfter x xs

def increasing : List Nat → Bool
  | [] => true
  | x :: xs => increasingAfter x xs

def insertCodes (used : Nat) : List Nat → Bool
  | [] => true
  | k :: ks => !used.testBit k && insertCodes (used ||| (1 <<< k)) ks

theorem insertCodes_sound (keys : List Nat) (used : Nat) (h : insertCodes used keys = true) :
    keys.Nodup ∧ ∀ k ∈ keys, used.testBit k = false := by
  induction keys generalizing used with
  | nil => simp
  | cons k ks ih =>
    simp only [insertCodes, Bool.and_eq_true] at h
    obtain ⟨hn, excludes⟩ := ih _ h.2
    have fresh : used.testBit k = false := by
      cases hb : used.testBit k <;> simp_all
    have absent : k ∉ ks := by
      intro hk
      have impossible := excludes k hk
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at impossible
      simp at impossible
    refine ⟨List.nodup_cons.mpr ⟨absent, hn⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hhead | htail
    · simpa [hhead] using fresh
    · have bits := excludes x htail
      rw [Nat.testBit_or] at bits
      exact (Bool.or_eq_false_iff.mp bits).1


def advance : Nat → List Nat → Nat
  | used, [] => used
  | used, k :: ks => advance (used ||| (1 <<< k)) ks

theorem insert_append (used : Nat) (a b : List Nat) :
    insertCodes used (a ++ b) = (insertCodes used a && insertCodes (advance used a) b) := by
  induction a generalizing used with
  | nil => simp [insertCodes,advance]
  | cons k ks ih =>
    simp only [List.cons_append, insertCodes, advance, ih]
    cases used.testBit k <;> simp

def validLine (r : List Nat) : Bool :=
  r.length == 3 && increasing r && r.all (fun x => decide (x ≤ 132))


def unpack : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n+1, w => [w/65536%256, w/256%256, w%256] :: unpack n (w/16777216)

structure Good (rows : List (List Nat)) (before after count : Nat) : Prop where
  safe : insertCodes before (rows.flatMap codes) = true
  next : advance before (rows.flatMap codes) = after
  valid : rows.all validLine = true
  rowCount : rows.length = count
  pairCount : (rows.flatMap codes).length = 3*count

theorem advance_append (m : Nat) (a b : List Nat) :
    advance m (a++b) = advance (advance m a) b := by
  induction a generalizing m with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem Good.append {a b : List (List Nat)} {m n k l r : Nat}
    (x : Good a m n l) (y : Good b n k r) : Good (a++b) m k (l+r) := by
  constructor
  · simp only [List.flatMap_append, insert_append, x.safe, x.next, y.safe, Bool.true_and]
  · rw [List.flatMap_append,advance_append,x.next,y.next]
  · simp [x.valid,y.valid]
  · rw [List.length_append,x.rowCount,y.rowCount]
  · rw [List.flatMap_append,List.length_append,x.pairCount,y.pairCount,Nat.mul_add]

theorem Good.empty (m : Nat) : Good [] m m 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩

structure Plane where
  points : List Nat
  triples : List (List Nat)

def closedPlane (p : Plane) : Bool :=
  let pairs := p.triples.flatMap codes
  p.points.length == 13 && increasing p.points && p.triples.length == 26 &&
    p.triples.all (fun r => r.all (fun x => p.points.any (fun y => y == x))) &&
    (codes p.points).all (fun k => pairs.any (fun j => k == j))

def disjoint : List Plane → Bool
  | [] => true
  | q :: qs => qs.all (fun v => q.points.all (fun x => !(v.points.any (fun y => y == x)))) && disjoint qs

end MO460505.Ambient
