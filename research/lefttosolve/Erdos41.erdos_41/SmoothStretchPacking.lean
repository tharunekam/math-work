module
prelude
public import SmoothStretchCrossing
public import WideDyadicHarmonic

@[expose] public section
namespace Erdos41.SmoothStretchPacking
open CrossingBoxes CrossingHorizon CrossingWindow CubicWindowPacking WideDyadicHarmonic

structure Stretch where
  start : Nat
  anchors : Nat
  middle : Nat
  offsets : Nat
  step : Nat

def Good (f : Nat → Nat) (X : Nat) (s : Stretch) : Prop :=
  0<s.anchors ∧ 2*s.anchors≤s.start ∧ s.offsets≤s.middle ∧ s.offsets*s.step≤X ∧
  (∀i,s.anchors≤i → i<2*s.anchors → f i≤s.middle^3) ∧
  (∀j,s.start≤j → j<s.start+16*s.middle → f (j+1)≤f j+s.step)

noncomputable def triples (s : Stretch) : List Triple :=
  (family (List.range s.anchors) (fun _ => family (List.range s.middle) (fun _ => List.range s.offsets))).map
    (fun z => (s.anchors+z.1,s.start+z.2.1,z.2.2))

theorem triple_mem {s : Stretch} {i j q : Nat} : (i,j,q)∈triples s ↔
    s.anchors≤i ∧ i<2*s.anchors ∧ s.start≤j ∧ j<s.start+s.middle ∧ q<s.offsets := by
  constructor
  · intro h
    obtain ⟨⟨u,v,w⟩,mem,eq⟩ := List.mem_map.mp h
    obtain ⟨uA,inner⟩ := mem_family.mp mem
    obtain ⟨vM,wR⟩ := mem_family.mp inner
    rw [List.mem_range] at uA vM wR
    cases eq
    change s.anchors≤s.anchors+u ∧ s.anchors+u<2*s.anchors ∧ s.start≤s.start+v ∧ s.start+v<s.start+s.middle ∧ w<s.offsets
    exact ⟨by omega,by omega,by omega,by omega,wR⟩
  · rintro ⟨ai,ii,bj,jj,qq⟩
    apply List.mem_map.mpr
    refine ⟨(i-s.anchors,j-s.start,q),mem_family.mpr ⟨List.mem_range.mpr (by omega),
      mem_family.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr qq⟩⟩,?_⟩
    change (s.anchors+(i-s.anchors),s.start+(j-s.start),q)=(i,j,q)
    rw [show s.anchors+(i-s.anchors)=i by omega,show s.start+(j-s.start)=j by omega]

theorem distinct (s : Stretch) : (triples s).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (distinct_family List.nodup_range
    (fun _ _ => distinct_family List.nodup_range (fun _ _ => List.nodup_range)))
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ _ _ different same
  have first := congrArg Prod.fst same
  have mid := congrArg (fun p : Triple => p.2.1) same
  have last := congrArg (fun p : Triple => p.2.2) same
  dsimp only at first mid last
  obtain rfl : a=d := by omega
  obtain rfl : b=e := by omega
  obtain rfl : c=f := last
  exact different rfl

theorem count (s : Stretch) : (triples s).length=s.anchors*s.middle*s.offsets := by
  have two : (family (List.range s.middle) (fun _ => List.range s.offsets)).length=s.middle*s.offsets := by
    simpa only [List.length_range] using length_family (List.range s.middle) _ s.offsets (fun _ _ => List.length_range)
  dsimp only [triples]
  rw [List.length_map]
  simpa only [List.length_range,Nat.mul_assoc] using
    length_family (List.range s.anchors) (fun _ => family (List.range s.middle) (fun _ => List.range s.offsets))
      (s.middle*s.offsets) (fun _ _ => two)

noncomputable def row (f : Nat → Nat) (z : Triple) : Row :=
  ⟨f z.1,f z.2.1,f (crossing f (f z.1+f z.2.1)+z.2.2)⟩

theorem identity {f : Nat → Nat} (inc : Increasing f) {x y : Triple} (eq : row f x=row f y) : x=y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,g⟩ := y
  have da := congrArg Row.x eq
  have eb := congrArg Row.y eq
  have gc := congrArg Row.z eq
  obtain rfl : a=d := (CrossingHorizon.injective inc).mp da
  obtain rfl : b=e := (CrossingHorizon.injective inc).mp eb
  have w := (CrossingHorizon.injective inc).mp gc
  change crossing f (f a+f b)+c=crossing f (f a+f b)+g at w
  obtain rfl : c=g := by omega
  rfl

/-- Middle rank intervals are disjoint; their smooth surroundings can
overlap. The sum of the ticket counts from every stretch uses one shared
one-sided integer interval of exactly X+1 possible signed values. -/
theorem budget (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (X : Nat)
    (ss : List Stretch) (nd : ss.Nodup) (ok : ∀s∈ss,Good f X s)
    (apart : ∀s∈ss,∀u∈ss,s≠u → ∀j,s.start≤j → j<s.start+s.middle →
      u.start≤j → j<u.start+u.middle → False) :
    measure ss (fun s => s.anchors*s.middle*s.offsets)≤X+1 := by
  let ts := ss.flatMap triples
  have unique : ts.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun s _ => distinct s,?_⟩
    apply List.Pairwise.imp_of_mem _ nd
    intro s u hs hu su x hx y hy eq
    obtain ⟨i,j,q⟩ := x
    subst y
    have a := triple_mem.mp hx
    have b := triple_mem.mp hy
    exact apart s hs u hu su j a.2.2.1 a.2.2.2.1 b.2.2.1 b.2.2.2.1
  have law (z : Triple) (hz : z∈ts) :
      (row f z).valid (fun x => ∃i,f i=x) ∧ -(X:Int)≤(row f z).signedValue ∧ (row f z).signedValue≤0 := by
    obtain ⟨i,j,q⟩ := z
    obtain ⟨s,hs,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨iA,iB,jA,jB,off⟩ := triple_mem.mp hz
    obtain ⟨pos,order,rt,cap,small,smooth⟩ := ok s hs
    obtain ⟨ij,jc,lo,hi⟩ := SmoothStretchCrossing.window f inc valid s.start s.middle s.offsets s.step
      i j q smooth (by omega) (by omega) (small i iA iB) jA jB rt off
    refine ⟨⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,inc _ _ ij,inc _ _ jc⟩,?_⟩
    change -(X:Int)≤(f i:Int)+f j-f (crossing f (f i+f j)+q) ∧
      (f i:Int)+f j-f (crossing f (f i+f j)+q)≤0
    constructor <;> omega
  let code := fun z : Triple => (-(row f z).signedValue).toNat
  have token := CubicDeletionCode.injection ts (List.range (X+1)) code unique
    (fun z hz => by
      obtain ⟨_,lo,hi⟩ := law z hz
      apply List.mem_range.mpr; dsimp only [code]; omega)
    (fun x y hx hy eq => by
      obtain ⟨vx,lx,ux⟩ := law x hx
      obtain ⟨vy,ly,uy⟩ := law y hy
      apply identity inc
      apply signed_injective _ valid _ _ vx vy
      dsimp only [code] at eq
      omega)
  have total (ls : List Stretch) : (ls.flatMap triples).length=measure ls (fun s => s.anchors*s.middle*s.offsets) := by
    induction ls with
    | nil => rfl
    | cons s ls ih =>
      change (triples s++ls.flatMap triples).length=s.anchors*s.middle*s.offsets+measure ls (fun u => u.anchors*u.middle*u.offsets)
      rw [List.length_append,count,ih]
  change (ss.flatMap triples).length≤(List.range (X+1)).length at token
  simpa only [total,List.length_range] using token

end Erdos41.SmoothStretchPacking
#print axioms Erdos41.SmoothStretchPacking.budget
