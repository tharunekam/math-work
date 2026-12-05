module
prelude
public import CubicComparison
public import CrossingScaleGeometry

@[expose] public section
namespace Erdos41.CubicHoleMultiplicative
open CrossingBoxes CrossingHorizon CrossingLocalBudget CrossingScaleGeometry CubicComparison

def budget (h : Nat) := G h*(6+1)^2
def stages (h : Nat) := 2*budget h+3
def finalIndex (h M : Nat) := 7*(base (stages h) M*4^(stages h))
def factor (h : Nat) := (h+1)*(7*(16^(stages h)*4^(stages h)))

/-- The common signed budget forces a failed comparison band in a
geometric rank interval whose ratio depends only on its band width. -/
theorem missing_index (A : Nat → Prop) (valid : ListTripleBridge.Unique A)
    {h M : Nat} (hp : 0<h) (mp : 0<M) :
    ∃i,base (stages h) M≤i ∧ i≤finalIndex h M ∧ ¬∃x,A x ∧ band h i x := by
  apply Classical.byContradiction
  intro no
  let L := stages h
  let m := width L M
  let r := offsets L
  let X := volume L M
  have active (i : Nat) (lo : base L M≤i) (hi : i≤finalIndex h M) : A (sample A h i) := by
    apply honest A
    exact Classical.byContradiction (fun miss => no ⟨i,lo,hi,miss⟩)
  have members (z : Ticket) (hz : z∈catalog L m r) :
      allThree A (CrossingWindow.record (sample A h) (m z.1) z.2) := by
    obtain ⟨j,t⟩ := z
    obtain ⟨jL,ht⟩ := mem_family.mp hz
    have small := List.mem_range.mp jL
    have width := width_bounds L M j (Nat.le_of_lt small)
    apply local_members A hp (positive mp j) (cap mp j) ht
    intro i lo hi
    exact active i (Nat.le_trans width.1 lo) (Nat.le_trans hi (Nat.mul_le_mul_left 7 width.2))
  have limit := retained A (sample A h) (G h) 6 L X m r (inc A hp) valid (gaps A hp)
    (fun _ pos => horizon A hp pos) (fun j _ => positive mp j) (fun j _ => cap mp j)
    (count L M) (fun i j lt _ => separate L M i j lt) (catalog L m r)
    (distinct_catalog L m r) (fun _ hz => hz) members
  rw [length_catalog L X m r (count L M)] at limit
  have xp : 0<X := volume_pos mp
  change (2*budget h+3)*X≤2*(budget h*X)+1 at limit
  rw [Nat.add_mul,Nat.mul_assoc] at limit
  omega

theorem missing_run (A : Nat → Prop) (valid : ListTripleBridge.Unique A)
    {h M : Nat} (hp : 0<h) (mp : 0<M) :
    ∃k,M≤k ∧ k≤factor h*M ∧ ∀x,A x → k^3≤x → (k+h)^3≤x := by
  obtain ⟨i,lo,hi,empty⟩ := missing_index A valid hp mp
  have lower : M≤start h i := Nat.le_trans (lower_base (stages h) M)
    (Nat.le_trans lo (Nat.le_mul_of_pos_left i (Nat.succ_pos _)))
  have scale : (h+1)*finalIndex h M=factor h*M := by dsimp [finalIndex,factor,base]; ac_rfl
  have upper := Nat.mul_le_mul_left (h+1) hi
  rw [scale] at upper
  refine ⟨start h i,lower,upper,fun x hx above => ?_⟩
  exact Nat.le_of_not_gt (fun below => empty ⟨x,hx,above,below⟩)

end Erdos41.CubicHoleMultiplicative
#print axioms Erdos41.CubicHoleMultiplicative.missing_index
#print axioms Erdos41.CubicHoleMultiplicative.missing_run
