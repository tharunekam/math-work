module
prelude
public import CubicPolynomialWitness
public import ListTripleBridge

@[expose] public section
namespace Erdos41.CubicPolynomialCollision

private theorem inRange (f : Nat → Nat) (i j k : Nat) :
    ∀ x, x ∈ [f i,f j,f k] → ∃ n, f n = x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨i,rfl⟩
  · exact ⟨j,rfl⟩
  · exact ⟨k,rfl⟩

/-- A rational cubic law holding on a whole tail of a strictly increasing
natural-valued enumeration contradicts the list form of triple-sum uniqueness. -/
theorem no_eventual_rational_cubic (f : Nat → Nat) (M : Nat) (a b c d q : Int)
    (ha : 0 < a) (hq : q ≠ 0)
    (mono : ∀ i j, M ≤ i → i < j → f i < f j)
    (law : ∀ n, M ≤ n → q * (f n : Int) = value a b c d (n : Int)) :
    ¬ Erdos41.ListTripleBridge.Unique (fun x => ∃ n, f n = x) := by
  intro uniq
  obtain ⟨i,j,l,i',j',l',hi,hj,hl,hi',hj',hl',hii,hji,hli,he⟩ :=
    late_collision a b c d (M : Int) ha
  have atLaw (x : Int) (hx : max (M : Int) 0 ≤ x) :
      q * (f x.toNat : Int) = value a b c d x := by
    have hc : (x.toNat : Int) = x := by omega
    have hh := law x.toNat (by omega)
    simpa only [hc] using hh
  have scaled : q*((f i.toNat : Int)+(f j.toNat : Int)+(f l.toNat : Int)) =
      q*((f i'.toNat : Int)+(f j'.toNat : Int)+(f l'.toNat : Int)) := by
    simpa only [Int.mul_add, atLaw i hi, atLaw j hj, atLaw l hl,
      atLaw i' hi', atLaw j' hj', atLaw l' hl'] using he
  have hs := Int.eq_of_mul_eq_mul_left hq scaled
  have perm : [f i.toNat,f j.toNat,f l.toNat].Perm [f i'.toNat,f j'.toNat,f l'.toNat] :=
    uniq _ _ (inRange f _ _ _) (inRange f _ _ _) rfl rfl
      (by simp only [List.sum_cons, List.sum_nil, Nat.add_zero]; omega)
  have hm := perm.mem_iff.mpr (show f i'.toNat ∈ [f i'.toNat,f j'.toNat,f l'.toNat] from .head _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hiLt := mono i.toNat i'.toNat (by omega) (by omega)
  have hjLt := mono j.toNat i'.toNat (by omega) (by omega)
  have hlLt := mono l.toNat i'.toNat (by omega) (by omega)
  omega

end Erdos41.CubicPolynomialCollision
#print axioms Erdos41.CubicPolynomialCollision.no_eventual_rational_cubic
