module
prelude
public import Init

@[expose] public section
namespace Erdos41.ContactBin

structure Chunk where
  lo : Nat
  hi : Nat
  count : Nat

def width (c : Chunk) := c.hi-c.lo
def Before (x y : Chunk) := x.hi≤y.lo

private theorem total_width (xs : List Chunk) (u v : Nat) (ord : xs.Pairwise Before)
    (inside : ∀ x∈xs, u≤x.lo ∧ x.lo≤x.hi ∧ x.hi≤v) :
    (xs.map width).sum≤v-u := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    obtain ⟨xu,xpos,xv⟩ := inside x (by simp)
    have r := ih x.hi rest (by
      intro y hy
      have os := inside y (List.mem_cons_of_mem x hy)
      exact ⟨first y hy,os.2⟩)
    simp only [List.map_cons,List.sum_cons,width]
    omega

private theorem total_count (xs : List Chunk) (p q : Nat)
    (weigh : ∀ x∈xs, p*x.count≤q*width x) :
    p*(xs.map Chunk.count).sum≤q*(xs.map width).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := weigh x (by simp)
    have r := ih (fun y hy => weigh y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

private theorem ends (first last : Chunk) (mid : List Chunk) (u v M p q : Nat)
    (ord : (first::(mid++[last])).Pairwise Before)
    (touch : ∀ c∈first::(mid++[last]), c.lo<v ∧ u<c.hi)
    (size : ∀ c∈first::(mid++[last]), c.lo≤c.hi ∧ c.count≤M ∧ p*c.count≤q*width c) :
    p*((first::(mid++[last])).map Chunk.count).sum≤q*(v-u)+2*(p*M) := by
  have boundL := (size first (by simp)).2.1
  have boundR := (size last (by simp)).2.1
  have touchL := (touch first (by simp)).2
  have touchR := (touch last (by simp)).1
  obtain ⟨left,tail⟩ := List.pairwise_cons.mp ord
  obtain ⟨order,_,right⟩ := List.pairwise_append.mp tail
  have memMid (x : Chunk) (hm : x∈mid) : x∈first::(mid++[last]) := by simp [hm]
  have span := total_width mid u v order (by
    intro x hx
    have fl : first.hi≤x.lo := left x (by simp [hx])
    have lr : x.hi≤last.lo := right x hx last (by simp)
    exact ⟨by omega,(size x (memMid x hx)).1,by omega⟩)
  have middle := total_count mid p q (fun x hx => (size x (memMid x hx)).2.2)
  have budget := Nat.le_trans middle (Nat.mul_le_mul_left q span)
  have leftB := Nat.mul_le_mul_left p boundL
  have rightB := Nat.mul_le_mul_left p boundR
  simp only [List.map_cons,List.map_append,List.map_nil,List.sum_cons,List.sum_append,
    List.sum_nil,Nat.add_zero,Nat.mul_add]
  omega

/-- A bin of width v-u can meet at most two partially covered disjoint
chunks. Its total selected mass is bounded uniformly even when the points
inside each chunk cluster arbitrarily. -/
theorem histogram (xs : List Chunk) (u v M p q : Nat) (ord : xs.Pairwise Before)
    (touch : ∀ c∈xs, c.lo<v ∧ u<c.hi)
    (size : ∀ c∈xs, c.lo≤c.hi ∧ c.count≤M ∧ p*c.count≤q*width c) :
    p*(xs.map Chunk.count).sum≤q*(v-u)+2*(p*M) := by
  cases xs with
  | nil => simp
  | cons a ys =>
    by_cases empty : ys=[]
    · subst ys
      have b := Nat.mul_le_mul_left p (size a (by simp)).2.1
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    · obtain ⟨mid,last,h⟩ : ∃ (mid : List Chunk) (last : Chunk), ys=mid++[last] :=
        ⟨ys.dropLast,ys.getLast empty,(List.dropLast_concat_getLast empty).symm⟩
      subst ys
      exact ends a last mid u v M p q ord touch size

end Erdos41.ContactBin
#print axioms Erdos41.ContactBin.histogram
