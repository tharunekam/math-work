import OptionalCircleStability
import DenseRegularPolygon
import ElevenQuotients

namespace Erdos132.CircleMinimizerTypes
open Finset CircleRootEnclosure
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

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
theorem table_from_six (n : ℕ) (large : 6≤n) (centered : Bool) (t : ℕ)
    (encloses : if centered then n≤t+1 else n≤t) :
    count centered t=minimum n ↔ admits n centered t := by
  cases centered <;>
    rcases residue n with hn|hn|hn|hn|hn|hn <;>
    by_cases div : 6∣t <;>
    simp [admits,count,minimum,hn,div] at * <;> omega

theorem table (n : ℕ) (large : 10≤n) (centered : Bool) (t : ℕ)
    (encloses : if centered then n≤t+1 else n≤t) :
    count centered t=minimum n ↔ admits n centered t :=
  table_from_six n (by omega) centered t encloses

theorem order_le {n t : ℕ} {c : Bool} (admitted : admits n c t) : t≤n+2 := by
  cases c <;> simp [admits] at admitted <;> omega

/-- Necessary and sufficient classification of all minimizing configurations
at order six or above. No generic-position, maximality, lattice, or nonempty
circle assumptions are added. An enclosure has the given center, radius and
a freely chosen angular phase. -/
theorem classify_from_six {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (large : 6≤A.card) (cover : ∀x∈A,x=o ∨ dist o x=r) :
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
    let X:=units B o
    let t:=(X/X).card
    have circle (x : Plane) (hx : x∈B) : dist o x=r :=
      (cover x (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1
    have nonempty : B.Nonempty := card_pos.mp (by omega)
    have cardX : X.card=B.card := units_card hr circle
    have bpal : (TwoRingGeometry.spectrum B).card≤(rareDistances A).card+1 :=
      OptionalCircleStability.old_palette hr cover
    have limited : t≤2*(TwoRingGeometry.spectrum B).card+1 := quotient_card hr circle
    have few : (rareDistances A).card≤A.card/2 := by rw [minimizing,minimum];omega
    have small : 2*t<3*X.card := by
      by_contra fail
      have n8 : A.card=8 := by
        rw [minimum] at minimizing
        by_cases residue_le : A.card%6≤1 <;> simp only [residue_le,if_true,if_false] at minimizing <;> omega
      have b7 : B.card=7 := by omega
      have q11 : t=11 := by omega
      have oldFive : (TwoRingGeometry.spectrum B).card=5 := by omega
      have present : o∈A := by
        by_contra absent
        have restore : B=A := erase_eq_of_notMem absent
        rw [restore,n8] at b7
        omega
      have contains : r∈TwoRingGeometry.spectrum B := by
        by_contra missing
        have extra:=card_le_card (CircleSharpDefect.radius_rare_of_absent hr circle nonempty missing)
        have restore : insert o B=A := insert_erase present
        rw [card_insert_of_notMem missing,restore] at extra
        omega
      obtain ⟨q,member,primitive⟩:=CircleOrderSix.radius_quotient hr circle contains
      have power:=ElevenQuotients.powers X (by omega) q11 q member
      have actual : (q:ℂ)^11=1 := by
        simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg (fun z : ℂˣ=>(z:ℂ)) power
      have impossible:=primitive.dvd_of_pow_eq_one actual
      omega
    obtain ⟨ht,a,ha,norm,sub⟩:=group_cover hr circle nonempty small
    have upper : t≤2*(rareDistances A).card+3 := by omega
    have fit:=card_le_card sub
    rw [polygonOf_card] at fit
    change B.card≤t at fit
    have rich : t+2≤2*B.card := by
      by_cases high : 7≤A.card
      · omega
      · have n6 : A.card=6 := by omega
        have two : (rareDistances A).card=2 := by rw [minimizing,n6] <;> decide
        omega
    have key:=physical t ht a ha sub rich
    exact ⟨t,ht,(table_from_six _ large c t (room fit)).mp (key.symm.trans minimizing),a,ha,norm,sub⟩
  · rintro ⟨t,ht,types,a,ha,_,sub⟩
    have fit:=card_le_card sub
    rw [polygonOf_card] at fit
    change B.card≤t at fit
    have upper:=order_le types
    have key:=physical t ht a ha sub (by omega)
    exact key.trans ((table_from_six _ large c t (room fit)).mpr types)

theorem classify {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (large : 10≤A.card) (cover : ∀x∈A,x=o ∨ dist o x=r) :
    (rareDistances A).card=minimum A.card ↔
      ∃t : ℕ, ∃ht : 0<t, admits A.card (decide (o∈A)) t ∧
        ∃a : ℂ, ∃ha : a≠0, ‖a‖=r ∧ A.erase o⊆polygonOf t ht (chart.symm o) a ha :=
  classify_from_six hr (by omega) cover

end Erdos132.CircleMinimizerTypes
#print axioms Erdos132.CircleMinimizerTypes.table_from_six
#print axioms Erdos132.CircleMinimizerTypes.classify_from_six
#print axioms Erdos132.CircleMinimizerTypes.table
#print axioms Erdos132.CircleMinimizerTypes.order_le
#print axioms Erdos132.CircleMinimizerTypes.classify
