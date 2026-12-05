module
prelude
public import Init
public import Init.Data.List.Nat.Range

@[expose] public section
namespace Erdos41.PrefixOffsetBudget

/-- An interval of radius E cannot contain two points of a stride
larger than 2E, even when the signed coefficients are negative. -/
theorem unique_raw (S E B z w : Int) (positive : 0<S) (narrow : 2*E<S)
    (lz : B-E≤S*z) (uz : S*z≤B+E) (lw : B-E≤S*w) (uw : S*w≤B+E) : z=w := by
  have excludes (a b : Int) (ab : a<b) (low : B-E≤S*a) (upper : S*b≤B+E) : False := by
    have step:=Int.mul_le_mul_of_nonneg_left (show a+1≤b by omega) (Int.le_of_lt positive)
    rw [Int.mul_add,Int.mul_one] at step
    omega
  by_cases eq : z=w
  · exact eq
  · rcases Int.lt_trichotomy z w with lt|same|gt
    · exact False.elim (excludes z w lt lz uw)
    · exact same
    · exact False.elim (excludes w z gt lw uz)

/-- For a record in which the last vertex remains after cancellation,
at most one offset can solve its signed equality. -/
theorem unique_offset (c a r s : Int) (nonzero : c≠0) (left : c*r=a) (right : c*s=a) : r=s := by
  have eq : c*(r-s)=0 := by rw [Int.mul_sub,left,right,Int.sub_self]
  rcases Int.mul_eq_zero.mp eq with zero|zero
  · exact False.elim (nonzero zero)
  · omega

/-- R forbidden offsets cannot exhaust the R+1 candidate positions. -/
theorem available (R : Nat) (bad : List Nat) (len : bad.length≤R) : ∃ t,t≤R ∧ t∉bad := by
  apply Classical.byContradiction
  intro no
  have incl : List.range (R+1) ⊆ bad := by
    intro t ht
    by_cases ok : t∈bad
    · exact ok
    · have lt:=List.mem_range.mp ht
      exact False.elim (no ⟨t,by omega,ok⟩)
  have cap:=List.Nodup.length_le_of_subset List.nodup_range incl
  simp only [List.length_range] at cap
  omega

end Erdos41.PrefixOffsetBudget
#print axioms Erdos41.PrefixOffsetBudget.unique_raw
#print axioms Erdos41.PrefixOffsetBudget.unique_offset
#print axioms Erdos41.PrefixOffsetBudget.available
