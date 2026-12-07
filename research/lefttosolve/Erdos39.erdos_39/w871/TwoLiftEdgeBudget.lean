module
prelude
public import TwoLiftGap
public import ArcEdgeBudget
public import Init.Data.Nat.Lemmas

public section

namespace Erdos39.TwoLiftEdge

open Erdos39.TwoLiftGap

/-- A physical adjacency in an arc of eligible digits, including its origin. -/
structure BadEdge (p c W w : Int) where
  i : Int
  u : Int
  start_nonneg : 0 ≤ i
  successor_lt : i+1 < 2*p
  origin_nonneg : 0 ≤ u
  origin_lt : u < 2*p
  before_lt : low p u i < w
  after_lt : low p u (i+1) < w
  short : mark c p u (i+1) - mark c p u i ≤ W

private theorem adjacent_congr (p u i : Int) :
    (low p u (i+1) - low p u i) % (2*p) = (8*i+5) % (2*p) := by
  unfold low
  rw [Int.emod_sub_emod, Int.sub_emod_emod]
  congr 1
  simp only [polynomial, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

private theorem double_reduce (a p : Int) : (2*(a%p))%p = (2*a)%p := by
  rw [Int.mul_emod 2 (a%p) p, Int.emod_emod, ← Int.mul_emod 2 a p]

private theorem cancel_double {p a b : Int} (hp : 0<p) (hodd : p%2=1)
    (he : (2*a)%p=(2*b)%p) : a%p=b%p := by
  apply Erdos39.ShiftedArcGeometry.rank_from_increment hodd
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hp)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hp)
  apply (Int.emod_add_cancel_right 1).mpr
  rwa [double_reduce, double_reduce]

private theorem same_rank_class {p i j : Int} (hp : 0<p) (hodd : p%2=1)
    (he : (8*i+5)%(2*p)=(8*j+5)%(2*p)) : i%p=j%p := by
  have hd : p ∣ 2*p := ⟨2,Int.mul_comm _ _⟩
  have h := congrArg (fun z : Int => z%p) he
  change (_%(2*p))%p=(_%(2*p))%p at h
  rw [Int.emod_emod_of_dvd _ hd, Int.emod_emod_of_dvd _ hd] at h
  have h8 := (Int.emod_add_cancel_right 5).mp h
  have hi : 8*i=2*(2*(2*i)) := by omega
  have hj : 8*j=2*(2*(2*j)) := by omega
  rw [hi,hj] at h8
  exact cancel_double hp hodd (cancel_double hp hodd (cancel_double hp hodd h8))

private def fall {p c W w : Int} (e : BadEdge p c W w) : Int :=
  low p e.u e.i - low p e.u (e.i+1)

private def row {p c W w : Int} (e : BadEdge p c W w) : Nat :=
  ((w-fall e-1)/2).toNat

private def slot {p c W w : Int} (e : BadEdge p c W w) : Nat :=
  (low p e.u (e.i+1)).toNat

private def liftIndex (p i : Int) : Nat := if i<p then 0 else 1

private theorem coordinates {p c W w : Int} {n : Nat} (hp : 0<p)
    (hw : w=c-W+2*(n:Int)) (heven : w%2=0) (e : BadEdge p c W w) :
    row e < n ∧ slot e ≤ 2*row e ∧
    w-fall e = 2*(row e:Int)+1 ∧ liftIndex p e.i < 2 := by
  have hz := Int.emod_nonneg (polynomial (e.i+1)-e.u) (show 2*p ≠ 0 by omega)
  change 0 ≤ low p e.u (e.i+1) at hz
  have hb := e.before_lt
  have hc := e.short
  unfold mark at hc
  rw [Int.mul_add,Int.mul_one] at hc
  have hpar := parity_difference (c:=0) (by decide) p e.u e.i (e.i+1)
  simp only [mark,Int.zero_mul,Int.zero_add] at hpar
  unfold row slot fall liftIndex
  split <;> omega

private theorem shell {r s : Nat} (hs : s≤2*r) : r*r+s < (r+1)*(r+1) := by
  simp only [Nat.succ_mul,Nat.mul_succ]
  omega

/-- The square shell r²,...,(r+1)²-1 holds all following-digit slots for
one odd decrement. Each slot has two physical lifts. -/
def edgeCode {p c W w : Int} {n : Nat} (hp : 0<p)
    (hw : w=c-W+2*(n:Int)) (heven : w%2=0) (e : BadEdge p c W w) :
    Fin (2*(n*n)) := by
  refine ⟨2*(row e*row e+slot e)+liftIndex p e.i, ?_⟩
  obtain ⟨hr,hs,_,hl⟩ := coordinates hp hw heven e
  have hx := shell hs
  have hm : (row e+1)*(row e+1) ≤ n*n := Nat.mul_le_mul hr hr
  omega

private theorem reduced_rank {p i : Int} (hi : 0≤i) (hi' : i<2*p) :
    i%p = if i<p then i else i-p := by
  split
  next h => exact Int.emod_eq_of_lt hi h
  next h =>
    have ht := Int.emod_eq_of_lt (a:=i-p) (b:=p) (by omega) (by omega)
    rwa [Int.sub_emod_right] at ht

/-- The code recovers both the physical start and the arc origin. Thus the
entire collection of bad edges over all origins has size at most 2n². -/
theorem edgeCode_injective {p c W w : Int} {n : Nat} (hp : 0<p) (hodd : p%2=1)
    (hw : w=c-W+2*(n:Int)) (heven : w%2=0) (a b : BadEdge p c W w)
    (he : edgeCode hp hw heven a = edgeCode hp hw heven b) : a=b := by
  obtain ⟨_,hsa,hda,hla⟩ := coordinates hp hw heven a
  obtain ⟨_,hsb,hdb,hlb⟩ := coordinates hp hw heven b
  have hv := congrArg Fin.val he
  change 2*(row a*row a+slot a)+liftIndex p a.i=2*(row b*row b+slot b)+liftIndex p b.i at hv
  have hsum : row a*row a+slot a=row b*row b+slot b := by omega
  have hl : liftIndex p a.i=liftIndex p b.i := by omega
  have hr : row a=row b := by
    by_cases hab : row a<row b
    · have hm : (row a+1)*(row a+1) ≤ row b*row b := Nat.mul_le_mul hab hab
      have hs := shell hsa
      omega
    · by_cases hba : row b<row a
      · have hm : (row b+1)*(row b+1) ≤ row a*row a := Nat.mul_le_mul hba hba
        have hs := shell hsb
        omega
      · omega
  have hd : fall a=fall b := by omega
  rw [hr] at hsum
  have hslot : slot a=slot b := Nat.add_left_cancel hsum
  have hz₁ := Int.emod_nonneg (polynomial (a.i+1)-a.u) (show 2*p ≠ 0 by omega)
  have hz₂ := Int.emod_nonneg (polynomial (b.i+1)-b.u) (show 2*p ≠ 0 by omega)
  change 0 ≤ low p a.u (a.i+1) at hz₁
  change 0 ≤ low p b.u (b.i+1) at hz₂
  unfold slot at hslot
  have hz : low p a.u (a.i+1) = low p b.u (b.i+1) := by omega
  unfold fall at hd
  have hi' : low p a.u (a.i+1) - low p a.u a.i = low p b.u (b.i+1) - low p b.u b.i := by omega
  have hh := congrArg (fun z : Int => z%(2*p)) hi'
  change (_-_)%(2*p)=(_-_)%(2*p) at hh
  rw [adjacent_congr,adjacent_congr] at hh
  have hi := same_rank_class hp hodd hh
  rw [reduced_rank a.start_nonneg (by have := a.successor_lt; omega),
    reduced_rank b.start_nonneg (by have := b.successor_lt; omega)] at hi
  have heq : a.i=b.i := by
    by_cases aa : a.i<p <;> by_cases bb : b.i<p <;> simp [liftIndex,aa,bb] at hl hi <;> omega
  rw [heq] at hz
  unfold low at hz
  have hu := (Int.emod_sub_cancel_left (polynomial (b.i+1))).mp hz
  rw [Int.emod_eq_of_lt a.origin_nonneg a.origin_lt, Int.emod_eq_of_lt b.origin_nonneg b.origin_lt] at hu
  cases a
  cases b
  cases heq
  cases hu
  rfl

end Erdos39.TwoLiftEdge
