import OptionalCircleStability
import DenseRegularPolygon

namespace Erdos132.CircleMinimizerTypes
open Finset CircleRootEnclosure
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Label on a regular enclosure with sufficiently many of its sites retained.
A center adds a new radius or makes the existing radius frequent. -/
def count (centered : Bool) (t : ℕ) :=
  if centered then (if 6∣t then t/2-1 else t/2+1) else t/2

/-- The proved extremal value at orders ten and above. -/
def minimum (n : ℕ) := n/2-(if n%6≤1 then 1 else 0)

/-- Each line lists all permissible regular enclosure orders, allowing arbitrary
choices of the omitted vertices. The size of the original set fixes the
number of vertices that are omitted. -/
def admits (n : ℕ) (centered : Bool) (t : ℕ) : Prop :=
  if centered then
    (n%6=0 ∧ t=n) ∨ ((n%6=1 ∨ n%6=2 ∨ n%6=4) ∧ t+1=n) ∨
    (n%6=4 ∧ t=n+2) ∨ (n%6=5 ∧ t=n+1)
  else
    2≤n%6 ∧ (t=n ∨ ((n%6=2 ∨ n%6=4) ∧ t=n+1))

private theorem residue (n : ℕ) :
    n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega

set_option maxHeartbeats 2000000 in
theorem table (n : ℕ) (large : 10≤n) (centered : Bool) (t : ℕ)
    (encloses : if centered then n≤t+1 else n≤t) :
    count centered t=minimum n ↔ admits n centered t := by
  cases centered <;>
    rcases residue n with hn|hn|hn|hn|hn|hn <;>
    by_cases div : 6∣t <;>
    simp [admits,count,minimum,hn,div] at * <;> omega

theorem order_le {n t : ℕ} {c : Bool} (admitted : admits n c t) : t≤n+2 := by
  cases c <;> simp [admits] at admitted <;> omega

/-- Necessary and sufficient classification of all minimizing configurations
at order ten or above. No generic-position, maximality, lattice, or nonempty
circle assumptions are added. An enclosure has the given center, radius and
a freely chosen angular phase. -/
theorem classify {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (large : 10≤A.card) (cover : ∀x∈A,x=o ∨ dist o x=r) :
    (rareDistances A).card=minimum A.card ↔
      ∃t : ℕ, ∃ht : 0<t, admits A.card (decide (o∈A)) t ∧
        ∃a : ℂ, ∃ha : a≠0, ‖a‖=r ∧ A.erase o⊆polygonOf t ht (chart.symm o) a ha := by
  classical
  let B:=A.erase o
  let c:=decide (o∈A)
  have near : A.card-1≤B.card := by
    by_cases present : o∈A
    · exact (card_erase_of_mem present).ge
    · rw [show B=A from erase_eq_of_notMem present];omega
  have room {t : ℕ} (fits : B.card≤t) : if c then A.card≤t+1 else A.card≤t := by
    by_cases present : o∈A
    · simpa [c,present] using (show A.card≤t+1 by omega)
    · have same : B=A := erase_eq_of_notMem present
      simpa [c,present,same] using fits
  have physical (t : ℕ) (ht : 0<t) (a : ℂ) (ha : a≠0)
      (sub : B⊆polygonOf t ht (chart.symm o) a ha) (rich : t+2≤2*B.card) :
      (rareDistances A).card=count c t := by
    obtain ⟨plain,center⟩:=DenseRegularPolygon.profile ht o ha B sub rich
    by_cases present : o∈A
    · have restore : insert o B=A := insert_erase present
      rw [restore] at center
      simpa [count,c,present] using center
    · have restore : B=A := erase_eq_of_notMem present
      rw [restore] at plain
      simpa [count,c,present] using plain
  constructor
  · intro minimizing
    have few : (rareDistances A).card≤A.card/2 := by
      rw [minimizing,minimum]
      omega
    obtain ⟨t,ht,lower,upper,a,ha,norm,sub,_,_⟩:=OptionalCircleStability.from_budget hr cover (by omega)
    have fit:=card_le_card sub
    rw [polygonOf_card] at fit
    change B.card≤t at fit
    have key:=physical t ht a ha sub (by omega)
    exact ⟨t,ht,(table _ large c t (room fit)).mp (key.symm.trans minimizing),a,ha,norm,sub⟩
  · rintro ⟨t,ht,types,a,ha,_,sub⟩
    have fit:=card_le_card sub
    rw [polygonOf_card] at fit
    change B.card≤t at fit
    have upper:=order_le types
    have key:=physical t ht a ha sub (by omega)
    exact key.trans ((table _ large c t (room fit)).mpr types)

end Erdos132.CircleMinimizerTypes
#print axioms Erdos132.CircleMinimizerTypes.table
#print axioms Erdos132.CircleMinimizerTypes.order_le
#print axioms Erdos132.CircleMinimizerTypes.classify
