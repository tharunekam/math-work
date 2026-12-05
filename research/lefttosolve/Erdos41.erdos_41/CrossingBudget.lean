module
prelude
public import CrossingWindow

@[expose] public section
namespace Erdos41.CrossingBudget
open CrossingBoxes CrossingHorizon CrossingWindow CubicWindowPacking

private theorem distinguish {f m : Nat → Nat} {r : Nat → Nat} {L : Nat} (inc : Increasing f)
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

/-- Distinct rank blocks all spend the same signed-value budget. -/
theorem packed (f : Nat → Nat) (G D L n : Nat) (m r : Nat → Nat)
    (inc : Increasing f) (valid : ListTripleBridge.Unique (fun a => ∃i,f i=a)) (gap : Gaps f G)
    (horizon : ∀v,0<v → 2*f (3*v)≤f (D*v)) (pos : ∀j,j<L → 0<m j)
    (caps : ∀j,j<L → r j≤m j) (const : ∀j,j<L → m j*m j*r j=n)
    (separate : ∀i j,i<j → j<L → 2*m i≤m j) : L*n≤2*((G*(D+1)^2)*n)+1 := by
  let row (z : Ticket) := record f (m z.1) z.2
  let rows := (catalog L m r).map row
  have nodup : rows.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (distinct_catalog L m r)
    intro z w hz hw ne h
    exact ne (distinguish inc separate hz hw h)
  have good (u : Row) (hu : u∈rows) : u.valid (fun a => ∃i,f i=a) ∧
      -(((G*(D+1)^2)*n : Nat) : Int)≤u.signedValue ∧ u.signedValue≤0 := by
    obtain ⟨⟨j,t⟩,hz,rfl⟩ := List.mem_map.mp hu
    obtain ⟨jL,ht⟩ := mem_family.mp hz
    have small := List.mem_range.mp jL
    have br := block_row (D:=D) inc gap (horizon _ (pos j small)) (pos j small) (caps j small) ht
    rw [const j small] at br
    exact br
  have bound := shared_capacity (fun a => ∃i,f i=a) valid rows ((G*(D+1)^2)*n) nodup
    (fun u hu => (good u hu).1) (fun u hu => ⟨(good u hu).2.1,by have h := (good u hu).2.2; omega⟩)
  simpa only [rows,List.length_map,length_catalog L n m r const] using bound

end Erdos41.CrossingBudget
#print axioms Erdos41.CrossingBudget.packed
