import PrimeFiber

/-! Use a circulant as the class graph of the prime fiber construction.
For even degree k, the k class offsets are the first and last k/2 nonzero residues. -/
namespace Ramsey552.PrimeFiberOrders
open Ramsey552.CyclicRuler

def offset {k : Nat} (t : Nat) (i : Fin k) : Nat :=
  if i.val<k/2 then i.val+1 else t-k+i.val

private theorem offset_bounds {k t : Nat} (room : k<t) (i : Fin k) :
    0<offset t i ∧ offset t i<t := by
  have := i.isLt
  unfold offset
  split <;> omega

private theorem offset_injective {k t : Nat} (room : k<t) {i j : Fin k}
    (same : offset t i=offset t j) : i=j := by
  have := i.isLt;have := j.isLt
  apply Fin.ext
  unfold offset at same
  by_cases low : i.val<k/2 <;> by_cases low' : j.val<k/2 <;> simp [low,low'] at same <;> omega

def reverseIndex {k : Nat} (i : Fin k) : Fin k := ⟨k-1-i.val,by have := i.isLt;omega⟩

private theorem opposite {k t : Nat} (even : k%2=0) (room : k<t) (i : Fin k) :
    offset t i+offset t (reverseIndex i)=t := by
  have := i.isLt
  unfold offset reverseIndex
  dsimp only
  split <;> split <;> omega

def ClassAdj {k t : Nat} (x y : Fin t) : Prop := ∃ i : Fin k, Shift x y (offset t i)

private theorem symmetric {k t : Nat} (even : k%2=0) (room : k<t) {x y : Fin t}
    (edge : ClassAdj (k:=k) x y) : ClassAdj (k:=k) y x := by
  obtain ⟨i,shift⟩ := edge
  refine ⟨reverseIndex i,?_⟩
  have sum := opposite even room i
  rcases shift with h|h
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

private theorem irreflexive {k t : Nat} (room : k<t) (x : Fin t) : ¬ ClassAdj (k:=k) x x := by
  rintro ⟨i,h|h⟩ <;> have := offset_bounds room i <;> omega

private theorem class_degree {k t : Nat} (room : k<t) (x : Fin t) :
    ∃ f : Fin k→Fin t, (∀ i j, f i=f j → i=j) ∧ ∀ y, ClassAdj (k:=k) x y ↔ ∃ i, f i=y := by
  let f := fun i : Fin k => forward x (offset t i) (offset_bounds room i).2
  have coords (i : Fin k) : Shift x (f i) (offset t i) := shift_forward _ _ _
  refine ⟨f,?_,?_⟩
  · intro i j eq
    apply offset_injective room
    have h : Shift x (f j) (offset t i) := eq ▸ coords i
    have g := coords j
    have := offset_bounds room i;have := offset_bounds room j
    rcases h with h|h <;> rcases g with g|g <;> omega
  · intro y
    constructor
    · rintro ⟨i,hy⟩
      refine ⟨i,Fin.ext ?_⟩
      have hi := coords i;have := (f i).isLt;have := y.isLt
      rcases hi with hi|hi <;> rcases hy with hy|hy <;> omega
    · rintro ⟨i,rfl⟩
      exact ⟨i,coords i⟩

/-- Every multiple t*p with k<t≤p is supported at even degree k. -/
theorem possible {k t p : Nat} (even : k%2=0) (room : k<t) (region : t≤p)
    (prime : PrimeRuler.PrimeDivisor p) : RegularOrders.ExistsAt k (t*p) :=
  PrimeFiber.class_order (E:=ClassAdj (k:=k)) (symmetric even room) (irreflexive room)
    region (by omega) prime (class_degree room)

#print axioms possible
end Ramsey552.PrimeFiberOrders
