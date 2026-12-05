module
prelude
public import WideScaleIntegral

@[expose] public section
namespace Erdos41.WideDyadicHarmonic
open CrossingBoxes CrossingScaleGeometry CrossingWeightedSum WideScaleIntegral
open WideCubicModel WideCubicDeletion WideCubicScaleMass
open CubicDeletionBox (pick pick_mem pick_nodup)

def measure {α : Type} (xs : List α) (w : α → Nat) := (xs.map w).sum

theorem family_measure {α β : Type} (xs : List α) (ys : α → List β) :
    (family xs ys).length=measure xs (fun x => (ys x).length) := by
  induction xs with
  | nil => simp [family,measure]
  | cons x xs ih =>
    change (((ys x).map (fun y => (x,y)))++family xs ys).length=_
    simp only [List.length_append,List.length_map,ih,measure,List.map_cons,List.sum_cons]

theorem measure_congr {α : Type} (xs : List α) (f g : α → Nat) (eq : ∀x,x∈xs → f x=g x) :
    measure xs f=measure xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x+measure xs f=g x+measure xs g
    rw [eq x List.mem_cons_self,ih (fun y hy => eq _ (List.mem_cons_of_mem _ hy))]

theorem measure_mul {α : Type} (xs : List α) (f : α → Nat) (K : Nat) :
    measure xs (fun x => K*f x)=K*measure xs f := by
  induction xs with
  | nil => simp [measure]
  | cons x xs ih =>
    change K*f x+measure xs (fun z => K*f z)=K*(f x+measure xs f)
    rw [ih,Nat.mul_add]

noncomputable def globalBad (A : Nat → Prop) (h M : Nat) : List Nat :=
  let L := levels h
  pick (fun i => base L M≤i ∧ ¬∃x,A x ∧ band h i x) (List.range (7*U L M+1))

theorem global_mem {A : Nat → Prop} {h M i : Nat} :
    i∈globalBad A h M ↔ base (levels h) M≤i ∧ i≤7*U (levels h) M ∧ ¬∃x,A x ∧ band h i x := by
  rw [globalBad,pick_mem,List.mem_range]
  change (i<7*U (levels h) M+1 ∧ base (levels h) M≤i ∧ ¬∃x,A x ∧ band h i x) ↔ _
  constructor
  · rintro ⟨hi,lo,empty⟩; exact ⟨lo,by omega,empty⟩
  · rintro ⟨lo,hi,empty⟩; exact ⟨by omega,lo,empty⟩

private theorem far (L M v w : Nat) (sep : v+2≤w) : 16*width L M v≤width L M w := by
  have p := Nat.mul_le_mul_left (base L M) (Nat.pow_le_pow_right (by decide : 0<4) sep)
  rw [Nat.pow_add] at p
  have e : base L M*(4^v*4^2)=16*width L M v := by dsimp [width]; grind only
  rw [e] at p
  exact p

/-- Each globally failed index lies in at most two scale windows. Encoding
their parity preserves all normalized weights as integer reciprocal units. -/
theorem harmonic_mass (A : Nat → Prop) (valid : ListTripleBridge.Unique A) {h M : Nat}
    (hp : 0<h) (mp : 0<M) :
    let L := levels h
    L*U L M≤984*measure (globalBad A h M) (fun i => (7*U L M)/i) := by
  let L := levels h
  let m := width L M
  let P := 7*U L M
  let allBad := globalBad A h M
  let W := weightCode L
  let local_ := fun j => family (bad A h (m j)) (fun _ => List.range (W j))
  let source := family (List.range L) local_
  let pair := fun i => family (List.range 2) (fun _ => List.range (P/i))
  let dest := family allBad pair
  let encode := fun z : Triple => (z.2.1,z.1%2,z.2.2)
  have srcnd : source.Nodup := distinct_family List.nodup_range (fun j _ =>
    distinct_family (pick_nodup _ List.nodup_range) (fun _ _ => List.nodup_range))
  have index {j i t : Nat} (hz : (j,i,t)∈source) :
      j<L ∧ i∈bad A h (m j) ∧ t<W j := by
    obtain ⟨jL,ht⟩ := mem_family.mp hz
    obtain ⟨hi,hw⟩ := mem_family.mp ht
    exact ⟨List.mem_range.mp jL,hi,List.mem_range.mp hw⟩
  have included (z : Triple) (hz : z∈source) : encode z∈dest := by
    obtain ⟨j,i,t⟩ := z
    obtain ⟨jl,bi,tw⟩ := index hz
    obtain ⟨low,top,empty⟩ := bad_mem.mp bi
    have widths := width_bounds L M j (Nat.le_of_lt jl)
    have inbad : i∈allBad := global_mem.mpr
      ⟨Nat.le_trans widths.1 low,Nat.le_trans top (Nat.mul_le_mul_left 7 widths.2),empty⟩
    have jp : 0<i := Nat.lt_of_lt_of_le (positive (L:=L) mp j) low
    have room := Nat.mul_le_mul_left (W j) top
    have eq : W j*(7*m j)=P := by
      change weightCode L j*(7*width L M j)=7*U L M
      rw [←product L M j jl]; ac_rfl
    rw [eq] at room
    have tcap := Nat.lt_of_lt_of_le tw ((Nat.le_div_iff_mul_le jp).2 room)
    exact mem_family.mpr ⟨inbad,mem_family.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),List.mem_range.mpr tcap⟩⟩
  have inject (z w : Triple) (hz : z∈source) (hw : w∈source) (same : encode z=encode w) : z=w := by
    obtain ⟨j,i,t⟩ := z
    obtain ⟨v,k,u⟩ := w
    change (i,j%2,t)=(k,v%2,u) at same
    have ik := congrArg Prod.fst same
    have tag := congrArg (fun x : Triple => x.2.1) same
    have tu := congrArg (fun x : Triple => x.2.2) same
    dsimp only at ik tag tu
    subst k; subst u
    have b := bad_mem.mp (index hz).2.1
    have c := bad_mem.mp (index hw).2.1
    have jv : j=v := by
      by_cases lt : j<v
      · have beyond : 16*m j≤m v := far L M j v (by omega)
        have nonzero := positive (L:=L) mp j
        change 0<m j at nonzero
        omega
      by_cases gt : v<j
      · have beyond : 16*m v≤m j := far L M v j (by omega)
        have nonzero := positive (L:=L) mp v
        change 0<m v at nonzero
        omega
      omega
    subst v; rfl
  have maplen := CubicDeletionCode.injection source dest encode srcnd included inject
  have sourceLen : source.length=total (fun j => (bad A h (m j)).length*W j) L := by
    rw [family_total]
    apply WideScaleIntegral.congr
    intro j jl
    exact length_family _ _ _ (fun _ _ => List.length_range)
  have destLen : dest.length=2*measure allBad (fun i => P/i) := by
    rw [family_measure,←measure_mul]
    apply measure_congr
    intro i hi
    simpa only [List.length_range] using
      length_family (List.range 2) (fun _ => List.range (P/i)) (P/i) (fun _ _ => List.length_range)
  rw [sourceLen,destLen] at maplen
  have base_ := code_mass A valid hp mp
  change L*U L M≤492*total (fun j => (bad A h (m j)).length*W j) L at base_
  change L*U L M≤984*measure allBad (fun i => P/i)
  omega

end Erdos41.WideDyadicHarmonic
#print axioms Erdos41.WideDyadicHarmonic.harmonic_mass
