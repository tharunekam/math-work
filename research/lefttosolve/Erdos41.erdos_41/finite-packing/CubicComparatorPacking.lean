module
prelude
public import CubicComparatorSamples
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.OfNat
public import Init.Grind
public import Init.Omega

@[expose] public section
namespace Erdos41.CubicComparatorPacking
open CubicWindowPacking

def err (f : Nat → Nat) (p q : Nat) (t : Int) (i : Nat) : Int :=
  (q:Int)*((f i:Int)-t)-((p*i^3:Nat):Int)

def Close (f : Nat → Nat) (p q : Nat) (t : Int) (w i : Nat) : Prop :=
  -((p*w:Nat):Int) ≤ err f p q t i ∧ err f p q t i ≤ ((p*w:Nat):Int)

def image (f : Nat → Nat) (r : Row) : Row := ⟨f r.x,f r.y,f r.z⟩

private theorem bounded (f : Nat → Nat) (p q W H : Nat) (t : Int)
    (pos : 0<q) (cap : 4*(p*W)≤q*H) (r : Row)
    (model : r.x^3+r.y^3≤r.z^3 ∧ r.z^3≤r.x^3+r.y^3+W)
    (a : Close f p q t W r.x) (b : Close f p q t W r.y) (c : Close f p q t W r.z) :
    -(H:Int)≤(image f r).signedValue-t ∧ (image f r).signedValue-t≤(H:Int) := by
  obtain ⟨ix,iy,iz⟩ := r
  change ix^3+iy^3≤iz^3 ∧ iz^3≤ix^3+iy^3+W at model
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  obtain ⟨c₁,c₂⟩ := c
  let E := err f p q t
  change -((p*W:Nat):Int)≤E ix at a₁
  change E ix≤((p*W:Nat):Int) at a₂
  change -((p*W:Nat):Int)≤E iy at b₁
  change E iy≤((p*W:Nat):Int) at b₂
  change -((p*W:Nat):Int)≤E iz at c₁
  change E iz≤((p*W:Nat):Int) at c₂
  let V := (f ix:Int)+(f iy:Int)-(f iz:Int)-t
  change -(H:Int)≤V ∧ V≤(H:Int)
  have lo := Nat.mul_le_mul_left p model.1
  have hi := Nat.mul_le_mul_left p model.2
  simp only [Nat.mul_add] at lo hi
  have budget : 4*((p*W:Nat):Int)≤(q:Int)*(H:Int) := by omega
  have alg : (q:Int)*V = E ix+E iy-E iz+((p*ix^3:Nat):Int)+((p*iy^3:Nat):Int)-((p*iz^3:Nat):Int) := by
    dsimp [V,E,err]
    grind
  have qp : 0<(q:Int) := by omega
  constructor
  · apply Int.le_of_mul_le_mul_left (a:=(q:Int)) _ qp
    rw [Int.mul_neg,alg]
    omega
  · apply Int.le_of_mul_le_mul_left (a:=(q:Int)) _ qp
    rw [alg]
    omega

private theorem f_injective (f : Nat → Nat) (inc : ∀i j,i<j→f i<f j) {i j : Nat}
    (same : f i=f j) : i=j := by
  rcases Nat.lt_or_ge i j with lt | ge
  · have h := inc i j lt; omega
  · rcases Nat.lt_or_ge j i with lt | _
    · have h := inc j i lt; omega
    · omega

/-- Any individually selected good index rows draw from one physical interval. -/
theorem individual_budget (f : Nat → Nat) (inc : ∀i j,i<j→f i<f j)
    (unique : ListTripleBridge.Unique (fun a => ∃i,f i=a))
    (rows : List Row) (distinct : rows.Nodup) (p q W H : Nat) (t : Int) (qp : 0<q)
    (cap : 4*(p*W)≤q*H)
    (shaped : ∀r∈rows,r.x<r.y ∧ r.y<r.z ∧ r.x^3+r.y^3≤r.z^3 ∧ r.z^3≤r.x^3+r.y^3+W)
    (near : ∀r∈rows,Close f p q t W r.x ∧ Close f p q t W r.y ∧ Close f p q t W r.z) :
    rows.length≤2*H+1 := by
  let code (r : Row) := ((image f r).signedValue-t+(H:Int)).toNat
  have room (r : Row) (hr : r∈rows) :
      -(H:Int)≤(image f r).signedValue-t ∧ (image f r).signedValue-t≤(H:Int) := by
    have sh := shaped r hr
    have cl := near r hr
    exact bounded f p q W H t qp cap r sh.2.2 cl.1 cl.2.1 cl.2.2
  have proper (r : Row) (hr : r∈rows) : (image f r).valid (fun a => ∃i,f i=a) := by
    have sh := shaped r hr
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,inc _ _ sh.1,inc _ _ sh.2.1⟩
  have codes : (rows.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply distinct.imp_of_mem
    intro a b ha hb ne eq
    have ab := room a ha
    have bb := room b hb
    change ((image f a).signedValue-t+(H:Int)).toNat=((image f b).signedValue-t+(H:Int)).toNat at eq
    have e := CubicWindowPacking.signed_injective _ unique _ _ (proper a ha) (proper b hb) (by omega)
    obtain ⟨ax,ay,az⟩ := a
    obtain ⟨bx,byy,bz⟩ := b
    have x := f_injective f inc (congrArg Row.x e)
    have y := f_injective f inc (congrArg Row.y e)
    have z := f_injective f inc (congrArg Row.z e)
    exact ne (by cases x; cases y; cases z; rfl)
  have sub : rows.map code ⊆ List.range (2*H+1) := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
    have h := room r hr
    apply List.mem_range.mpr
    dsimp only [code]
    omega
  have paid := codes.length_le_of_subset sub
  simp only [List.length_map,List.length_range] at paid
  exact paid

/-- Arbitrarily sparse dyadic scale lists, arbitrary integer physical
translation, and a rational cubic coefficient all share one signed budget. -/
theorem necessary (f : Nat → Nat) (inc : ∀i j,i<j→f i<f j)
    (unique : ListTripleBridge.Unique (fun a => ∃i,f i=a))
    (scales : List Nat) (p q W H n : Nat) (t : Int) (qp : 0<q)
    (cap : 4*(p*W)≤q*H) (nd : scales.Nodup)
    (sep : ∀s∈scales,∀u∈scales,s≠u → 2*s≤u ∨ 2*u≤s)
    (size : ∀s∈scales, 0<s ∧ 150*(s*s)≤W ∧ W≤s^3 ∧ 5*s≤n)
    (near : ∀i,0<i→i≤n→Close f p q t W i) :
    scales.length*W ≤ 150*(2*H+1) := by
  let rows := CubicComparatorSamples.rows scales W
  have distinct : rows.Nodup := CubicComparatorSamples.all_distinct scales W nd sep
  have shaped (r : Row) (hr : r∈rows) :
      0<r.x ∧ r.x<r.y ∧ r.y<r.z ∧ r.z≤n ∧
        r.x^3+r.y^3≤r.z^3 ∧ r.z^3≤r.x^3+r.y^3+W := by
    obtain ⟨s,hs,layer⟩ := List.mem_flatMap.mp hr
    obtain ⟨sp,_,top,fin⟩ := size s hs
    have sh := CubicComparatorSamples.shape sp top layer
    have low := CubicComparatorSamples.first layer
    omega
  have paid := individual_budget f inc unique rows distinct p q W H t qp cap
    (fun r hr => by have h := shaped r hr; omega)
    (fun r hr => by
      have h := shaped r hr
      exact ⟨near _ (by omega) (by omega),near _ (by omega) (by omega),near _ (by omega) (by omega)⟩)
  have lower := CubicComparatorSamples.all_mass scales W (fun s hs => ⟨(size s hs).1,(size s hs).2.1⟩)
  exact Nat.le_trans lower (Nat.mul_le_mul_left 150 paid)

end Erdos41.CubicComparatorPacking
#print axioms Erdos41.CubicComparatorPacking.individual_budget
#print axioms Erdos41.CubicComparatorPacking.necessary

