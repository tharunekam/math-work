module
prelude
public import WideCubicModel

@[expose] public section
namespace Erdos41.WideCubicFibers
open CrossingBoxes CrossingWindow CrossingSharedValues WideCubicModel

noncomputable def cindex (A : Nat → Prop) (h m a b : Nat) :=
  crossing (sample A h) (sample A h (m+a)+sample A h (2*m+b))
noncomputable def third (A : Nat → Prop) (h m : Nat) (t : Triple) := cindex A h m t.1 t.2.1+t.2.2

theorem diameter (A : Nat → Prop) {h m a b d : Nat} (hp : 0<h) (mp : 0<m)
    (am : a<m) (bm : b<m) (dm : d<m) (order : b≤d)
    (same : cindex A h m a b=cindex A h m a d) : d-b≤243 := by
  let f := sample A h
  let c := cindex A h m a b
  have F := frame (inc A hp) mp am bm (horizon A hp mp)
  have Z := frame (inc A hp) mp am dm (horizon A hp mp)
  obtain ⟨_,jlt,cap,prev,_⟩ := F
  have other := Z.2.2.2.2
  change f (m+a)+f (2*m+d)≤f (cindex A h m a d) at other
  rw [←same] at other
  change f (m+a)+f (2*m+d)≤f c at other
  change f (c-1)<f (m+a)+f (2*m+b) at prev
  change 2*m+b<c at jlt
  change c≤6*m at cap
  have gap := gaps A hp (c-1)
  change f (c-1+1)≤f (c-1)+G h*(c-1+1)^2 at gap
  rw [show c-1+1=c by omega] at gap
  have scale := Nat.mul_le_mul_left (G h) (Nat.pow_le_pow_left cap 2)
  have factor : G h*(6*m)^2=243*spacing h m := by dsimp only [G,spacing]; grind only
  rw [factor] at scale
  have jump := many A hp (show m≤2*m+b by omega) (d-b)
  change f (2*m+b)+(d-b)*spacing h m≤f (2*m+b+(d-b)) at jump
  rw [show 2*m+b+(d-b)=2*m+d by omega] at jump
  have bounded : (d-b)*spacing h m≤243*spacing h m := by omega
  have sp : 0<spacing h m := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hp)) (Nat.pow_pos mp)
  exact Nat.le_of_mul_le_mul_right bounded sp

theorem residue (A : Nat → Prop) {h m a b d : Nat} (hp : 0<h) (mp : 0<m)
    (am : a<m) (bm : b<m) (dm : d<m) (same : cindex A h m a b=cindex A h m a d)
    (tag : b%244=d%244) : b=d := by
  by_cases bd : b≤d
  · have bounded := diameter A hp mp am bm dm bd same
    omega
  · have bounded := diameter A hp mp am dm bm (by omega) same.symm
    omega

/-- The number 244 of middle tags is independent of the requested width. -/
theorem third_count (A : Nat → Prop) (bad : List Nat) {h m : Nat} (hp : 0<h) (mp : 0<m)
    (r : Nat) (xs : List Triple) (nd : xs.Nodup) (box_ : ∀t,t∈xs → t∈box m r)
    (lost : ∀t,t∈xs → third A h m t∈bad) : xs.length≤bad.length*(m*(r*244)) := by
  let code := fun t : Triple => (third A h m t,t.1,t.2.2,t.2.1%244)
  rw [←CubicDeletionCode.tagged_length]
  apply CubicDeletionCode.injection xs (CubicDeletionCode.tagged bad m r 244) code nd
  · intro ⟨a,b,s⟩ ht
    obtain ⟨am,_,sr⟩ := mem_box.mp (box_ _ ht)
    exact CubicDeletionCode.tagged_mem.mpr ⟨lost _ ht,am,sr,Nat.mod_lt _ (by decide)⟩
  · intro ⟨a,b,s⟩ ⟨c,d,t⟩ hx hy eq
    obtain ⟨am,bm,_⟩ := mem_box.mp (box_ _ hx)
    obtain ⟨_,dm,_⟩ := mem_box.mp (box_ _ hy)
    change (cindex A h m a b+s,a,s,b%244)=(cindex A h m c d+t,c,t,d%244) at eq
    have fst := congrArg Prod.fst eq
    have snd := congrArg Prod.snd eq
    dsimp only at fst snd
    have ac := congrArg Prod.fst snd
    have rest := congrArg Prod.snd snd
    have st := congrArg Prod.fst rest
    have tag := congrArg Prod.snd rest
    dsimp only at ac st tag
    subst c; subst t
    have same : cindex A h m a b=cindex A h m a d := by omega
    have eqb := residue A hp mp am bm dm same tag
    subst d
    rfl

end Erdos41.WideCubicFibers
#print axioms Erdos41.WideCubicFibers.diameter
#print axioms Erdos41.WideCubicFibers.third_count
