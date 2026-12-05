module
prelude
public import ShiftConic
public import Init.Omega
public import Init.RCases
public import Init.Data.Int.Lemmas

@[expose] public section
namespace Erdos41.CompressedShiftMoments

private theorem two_l (x : Int) : 2*x=x+x := by omega
private theorem two_r (x : Int) : x*2=x+x := by omega
private theorem three_l (x : Int) : 3*x=x+x+x := by omega
private theorem three_r (x : Int) : x*3=x+x+x := by omega
private theorem four_l (x : Int) : 4*x=x+x+x+x := by omega
private theorem four_r (x : Int) : x*4=x+x+x+x := by omega
local macro "normalize_poly" : tactic => `(tactic|
  (simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.neg_mul,Int.mul_neg,
    Int.mul_one,Int.one_mul,two_l,two_r,three_l,three_r,four_l,four_r]
   simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
   omega))

private def line (a b c k : Int) := 2*a+2*b-4*c+3*k-2
private def diff (a b k : Int) := 2*a-2*b+3*k

private theorem second_identity (a b c k : Int) :
    quad a b c-quad (a+2*k) (b-k) (c-k)=(-2*k)*line a b c k := by
  unfold quad line
  normalize_poly

private theorem third_identity (a b c k : Int) :
    4*(cube a b c-cube (a+2*k) (b-k) (c-k))+
      (3*k)*(diff a b k*diff a b k+2*(k*k)-4)=
      (-3*k)*line a b c k*(2*a+2*b+4*c-k+2) := by
  unfold cube line diff
  normalize_poly

/-- The two actual convex index equations follow from the class-index and
literal quadratic moments of a nontrivial proposed mixed collision. -/
theorem convex_indices {a b c a' b' c' : Int} (separate : b≠b')
    (lag : b-b'=c-c') (linear : a-2*b+4*c=a'-2*b'+4*c')
    (quadratic : quad a b c=quad a' b' c') :
    4*c+2=2*a'+b+b' ∧ 4*c'+2=2*a+b+b' := by
  let k := b-b'
  have nk : k≠0 := by dsimp [k]; omega
  have ea : a'=a+2*k := by dsimp [k]; omega
  have eb : b'=b-k := by dsimp [k]; omega
  have ec : c'=c-k := by dsimp [k]; omega
  have eq := second_identity a b c k
  rw [←ea,←eb,←ec,quadratic] at eq
  have vanish : line a b c k=0 := (Int.mul_eq_zero.mp (by omega : (-2*k)*line a b c k=0)).resolve_left (by omega)
  unfold line at vanish
  omega

/-- The four exact integer moments recover an actual mixed triple, one vertex of each class. -/
theorem mixed_recovers {a b c a' b' c' : Int}
    (lag : b-b'=c-c') (linear : a-2*b+4*c=a'-2*b'+4*c')
    (quadratic : quad a b c=quad a' b' c') (cubic : cube a b c=cube a' b' c') :
    a=a' ∧ b=b' ∧ c=c' := by
  let k := b-b'
  have ea : a'=a+2*k := by dsimp [k]; omega
  have eb : b'=b-k := by dsimp [k]; omega
  have ec : c'=c-k := by dsimp [k]; omega
  rcases Classical.em (b=b') with same|ne
  · omega
  · have nk : k≠0 := by dsimp [k]; omega
    have ⟨v,_⟩ := convex_indices ne lag linear quadratic
    have zero : line a b c k=0 := by unfold line; omega
    have eq := third_identity a b c k
    rw [←ea,←eb,←ec,cubic,zero] at eq
    have vanish : diff a b k*diff a b k+2*(k*k)-4=0 :=
      (Int.mul_eq_zero.mp (by simpa using eq : (3*k)*(diff a b k*diff a b k+2*(k*k)-4)=0)).resolve_left (by omega)
    exact False.elim (nk (conic (by omega : diff a b k*diff a b k+2*(k*k)=4)))

end Erdos41.CompressedShiftMoments
#print axioms Erdos41.CompressedShiftMoments.conic
#print axioms Erdos41.CompressedShiftMoments.convex_indices
#print axioms Erdos41.CompressedShiftMoments.mixed_recovers
