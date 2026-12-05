module
prelude
public import CrossingWindow

@[expose] public section
namespace Erdos41.CrossingLocalBudget
open CrossingBoxes CrossingHorizon CrossingWindow CubicWindowPacking

theorem identity_of_rows {f m : Nat → Nat} {r : Nat → Nat} {L : Nat} (inc : Increasing f)
    (separate : ∀i j,i<j → j<L → 2*m i≤m j) {z w : Ticket}
    (hz : z∈catalog L m r) (hw : w∈catalog L m r)
    (eq : record f (m z.1) z.2=record f (m w.1) w.2) : z=w := by
  obtain ⟨i,a,b,s⟩ := z
  obtain ⟨j,c,d,t⟩ := w
  obtain ⟨iL,am,bm,sm⟩ := mem_catalog.mp hz
  obtain ⟨jL,cm,dm,tm⟩ := mem_catalog.mp hw
  have x := congrArg Row.x eq
  change f (m i+a)=f (m j+c) at x
  have ix := (injective inc).mp x
  have same : i=j := by
    by_cases lt : i<j
    · have caps := separate i j lt jL; omega
    by_cases gt : j<i
    · have caps := separate j i gt iL; omega
    omega
  subst j
  obtain rfl : a=c := by omega
  have y := congrArg Row.y eq
  change f (2*m i+b)=f (2*m i+d) at y
  have iy := (injective inc).mp y
  obtain rfl : b=d := by omega
  have zz := congrArg Row.z eq
  change f (crossing f (f (m i+a)+f (2*m i+b))+s)=
    f (crossing f (f (m i+a)+f (2*m i+b))+t) at zz
  have iz := (injective inc).mp zz
  obtain rfl : s=t := by omega
  rfl


def allThree (A : Nat → Prop) (u : Row) := A u.x ∧ A u.y ∧ A u.z

/-- Any subfamily whose three coordinates lie in the B₃ set satisfies the
shared budget, even when the comparison sequence itself contains filler values. -/
theorem retained (A : Nat → Prop) (f : Nat → Nat) (G D L X : Nat) (m r : Nat → Nat)
    (inc : Increasing f) (valid : ListTripleBridge.Unique A) (gap : Gaps f G)
    (horizon : ∀v,0<v → 2*f (3*v)≤f (D*v)) (pos : ∀j,j<L → 0<m j)
    (caps : ∀j,j<L → r j≤m j) (const : ∀j,j<L → m j*m j*r j=X)
    (separate : ∀i j,i<j → j<L → 2*m i≤m j) (kept : List Ticket)
    (unique : kept.Nodup) (subset : ∀z,z∈kept → z∈catalog L m r)
    (members : ∀z,z∈kept → allThree A (record f (m z.1) z.2)) :
    kept.length≤2*((G*(D+1)^2)*X)+1 := by
  let row := fun z : Ticket => record f (m z.1) z.2
  let rows := kept.map row
  have nodup : rows.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ unique
    intro z w hz hw ne eq
    exact ne (identity_of_rows inc separate (subset z hz) (subset w hw) eq)
  have good (u : Row) (hu : u∈rows) : u.valid A ∧
      -(((G*(D+1)^2)*X : Nat) : Int)≤u.signedValue ∧ u.signedValue≤0 := by
    obtain ⟨⟨j,t⟩,hz,rfl⟩ := List.mem_map.mp hu
    obtain ⟨jL,ht⟩ := mem_family.mp (subset _ hz)
    have small := List.mem_range.mp jL
    have br := block_row (D:=D) inc gap (horizon _ (pos j small)) (pos j small) (caps j small) ht
    rw [const j small] at br
    obtain ⟨ax,ay,az⟩ := members _ hz
    exact ⟨⟨ax,ay,az,br.1.2.2.2⟩,br.2⟩
  have bound := shared_capacity A valid rows ((G*(D+1)^2)*X) nodup
    (fun u hu => (good u hu).1) (fun u hu => ⟨(good u hu).2.1,by have h := (good u hu).2.2; omega⟩)
  simpa only [rows,List.length_map] using bound

end Erdos41.CrossingLocalBudget
#print axioms Erdos41.CrossingLocalBudget.retained
