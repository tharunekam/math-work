module
prelude
public import MovingSignedCells
public import CubicGapPartition

@[expose] public section
namespace Erdos41.MovingSignedPacking
open CrossingHorizon CrossingBoxes CubicWindowPacking WideDyadicHarmonic MovingSignedCells

abbrev Scale := Nat × Nat
abbrev Entry := Scale × Triple

noncomputable def tickets (H : Nat) (ss : List Scale) :=
  family ss (fun w => box w.1 (H/w.2))

noncomputable def row (f : Nat → Nat) (H : Nat) (p : Entry) : Row :=
  ⟨f (2*p.1.1+p.2.1),f (3*p.1.1+p.2.2.1),f (last f H p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)⟩

def disjoint (ss : List Scale) := ∀s∈ss,∀w∈ss,s≠w → ∀i,
  2*s.1≤i → i<3*s.1 → 2*w.1≤i → i<3*w.1 → False

/-- Across all good scales, sum the number of full cells reached at
each of the m² positive pairs. The integer window has only H values. -/
theorem budget (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (H : Nat) (ss : List Scale) (nd : ss.Nodup) (sep : disjoint ss)
    (good : ∀w∈ss,Good f H w.1 w.2) :
    measure ss (fun w => w.1*w.1*(H/w.2))≤H := by
  let xs := tickets H ss
  let v := row f H
  let code := fun p : Entry => (v p).x+(v p).y-(v p).z
  have regular (p : Entry) (hp : p∈xs) :
      (v p).valid (fun x => ∃i,f i=x) ∧ (v p).z≤(v p).x+(v p).y ∧ code p<H := by
    obtain ⟨w,a,b,t⟩ := p
    obtain ⟨hw,hm⟩ := mem_family.mp hp
    obtain ⟨am,bm,tr⟩ := mem_box.mp hm
    obtain ⟨ab,bc,_,_,_,paid,rng⟩ := pair_cell f inc H w.1 w.2 a b t (good w hw) am bm tr
    exact ⟨⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,inc _ _ ab,inc _ _ bc⟩,paid,rng⟩
  have recover (p q : Entry) (hp : p∈xs) (hq : q∈xs) (same : v p=v q) : p=q := by
    obtain ⟨w,a,b,t⟩ := p; obtain ⟨u,c,d,k⟩ := q
    obtain ⟨hw,hm⟩ := mem_family.mp hp; obtain ⟨hu,hn⟩ := mem_family.mp hq
    obtain ⟨am,bm,tr⟩ := mem_box.mp hm; obtain ⟨cm,dm,kr⟩ := mem_box.mp hn
    have ax := congrArg Row.x same
    have ay := congrArg Row.y same
    have az := congrArg Row.z same
    change f (2*w.1+a)=f (2*u.1+c) at ax
    change f (3*w.1+b)=f (3*u.1+d) at ay
    have i := (injective inc).mp ax
    have j := (injective inc).mp ay
    have equal : w=u := by
      apply Classical.byContradiction
      intro ne
      exact sep w hw u hu ne (2*w.1+a) (by omega) (by omega) (by omega) (by omega)
    subst u
    obtain rfl : a=c := by omega
    obtain rfl : b=d := by omega
    have ht := pair_cell f inc H w.1 w.2 a b t (good w hw) am bm tr
    have hk := pair_cell f inc H w.1 w.2 a b k (good w hw) am bm kr
    change f (last f H w.1 w.2 a b t)=f (last f H w.1 w.2 a b k) at az
    have tl := ht.2.2.2.1
    have th := ht.2.2.2.2.1
    rw [az] at tl th
    have tk := distinguish tl th hk.2.2.2.1 hk.2.2.2.2.1
    exact tk ▸ rfl
  have dist : xs.Nodup := distinct_family nd (fun w _ => distinct_box _ _)
  have pack := CubicDeletionCode.injection xs (List.range H) code dist
    (fun p hp => List.mem_range.mpr (regular p hp).2.2)
    (by
      intro p q hp hq eq
      have a := regular p hp
      have b := regular q hq
      apply recover p q hp hq
      apply signed_injective _ valid _ _ a.1 b.1
      change ((v p).x:Int)+(v p).y-(v p).z=((v q).x:Int)+(v q).y-(v q).z
      dsimp only [code] at eq
      omega)
  have total : xs.length=measure ss (fun w => w.1*w.1*(H/w.2)) := by
    change (family ss (fun w => box w.1 (H/w.2))).length=_
    rw [family_measure]; exact measure_congr _ _ _ (fun _ _ => length_box _ _)
  simpa only [total,List.length_range] using pack

end Erdos41.MovingSignedPacking
#print axioms Erdos41.MovingSignedPacking.budget
