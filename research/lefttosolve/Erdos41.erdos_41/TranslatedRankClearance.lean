module
prelude
public import CubicWindowPacking

@[expose] public section
namespace Erdos41.TranslatedRankClearance
open CubicWindowPacking

def proper (r : Row) : Prop := r.z ≠ r.x ∧ r.z ≠ r.y
instance (r : Row) : Decidable (proper r) := inferInstanceAs (Decidable (_ ∧ _))

private theorem support (P : Nat → Prop) {x y z : Nat} (hx : P x) (hy : P y) (hz : P z) :
    ∀ a, a ∈ [x,y,z] → P a := by
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

/-- A signed integer determines an unordered proper positive pair and its
negative vertex even when both positive entries are equal. -/
theorem proper_injective (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (r s : Row) (hr : P r.x ∧ P r.y ∧ P r.z ∧ r.x ≤ r.y ∧ proper r)
    (hs : P s.x ∧ P s.y ∧ P s.z ∧ s.x ≤ s.y ∧ proper s)
    (val : r.signedValue=s.signedValue) : r=s := by
  obtain ⟨x,y,z⟩ := r
  obtain ⟨u,v,w⟩ := s
  obtain ⟨hx,hy,hz,hxy,hzx,hzy⟩ := hr
  obtain ⟨hu,hv,hw,huv,hwu,hwv⟩ := hs
  change x ≤ y at hxy
  change u ≤ v at huv
  change z ≠ x at hzx
  change z ≠ y at hzy
  change w ≠ u at hwu
  change w ≠ v at hwv
  change (x:Int)+y-z=(u:Int)+v-w at val
  have perm : [x,y,w].Perm [u,v,z] :=
    uniq _ _ (support _ hx hy hw) (support _ hu hv hz) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have hz' := perm.mem_iff.mpr (show z ∈ [u,v,z] by simp)
  have hx' := perm.mem_iff.mp (show x ∈ [x,y,w] by simp)
  have hu' := perm.mem_iff.mpr (show u ∈ [u,v,z] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz' hx' hu'
  have zw : z=w := by omega
  have xu : x=u := by omega
  have yv : y=v := by omega
  cases zw; cases xu; cases yv; rfl

private def code (lo : Int) (r : Row) : Nat ⊕ (Nat × Nat) :=
  if proper r then .inl (r.signedValue-lo).toNat else .inr (r.z,r.signedValue.toNat)

private theorem deg_eq (r s : Row) (er : ¬proper r) (es : ¬proper s)
    (xy : r.x≤r.y) (uv : s.x≤s.y) (hz : r.z=s.z)
    (he : r.signedValue.toNat=s.signedValue.toNat) : r=s := by
  obtain ⟨x,y,z⟩ := r
  obtain ⟨u,v,w⟩ := s
  change ¬(z≠x ∧ z≠y) at er
  change ¬(w≠u ∧ w≠v) at es
  change x≤y at xy
  change u≤v at uv
  change z=w at hz
  change ((x:Int)+y-z).toNat=((u:Int)+v-w).toNat at he
  have xu : x=u := by omega
  have yv : y=v := by omega
  cases hz; cases xu; cases yv; rfl

private theorem length_product (a b : List Nat) :
    (a.flatMap fun z => b.map fun v => (z,v)).length=a.length*b.length := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.add_mul,Nat.one_mul,ih]
    omega

/-- Whole translated interval capacity, including all cancellations. The
two supplied lists cover the canceled vertex and the surviving vertex. -/
theorem interval_capacity (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (rows : List Row) (bases residuals : List Nat) (lo : Int) (width : Nat)
    (distinct : rows.Nodup)
    (valid : ∀r∈rows,P r.x ∧ P r.y ∧ P r.z ∧ r.x≤r.y)
    (bounds : ∀r∈rows,lo≤r.signedValue ∧ r.signedValue≤lo+(width:Nat))
    (degenerate : ∀r∈rows,¬proper r → r.z∈bases ∧ r.signedValue.toNat∈residuals) :
    rows.length≤width+1+bases.length*residuals.length := by
  let slots : List (Nat ⊕ (Nat × Nat)) := ((List.range (width+1)).map Sum.inl) ++
    ((bases.flatMap fun z => residuals.map fun v => (z,v)).map Sum.inr)
  have dc : (rows.map (code lo)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro r s hr hs hne eq
    apply hne
    have ar := valid r hr
    have as' := valid s hs
    have br := bounds r hr
    have bs := bounds s hs
    rcases Decidable.em (proper r) with pr | pr <;> rcases Decidable.em (proper s) with ps | ps
    · simp [code,pr,ps] at eq
      exact proper_injective P uniq r s ⟨ar.1,ar.2.1,ar.2.2.1,ar.2.2.2,pr⟩
        ⟨as'.1,as'.2.1,as'.2.2.1,as'.2.2.2,ps⟩ (by omega)
    · simp [code,pr,ps] at eq
    · simp [code,pr,ps] at eq
    · simp [code,pr,ps] at eq
      exact deg_eq r s pr ps ar.2.2.2 as'.2.2.2 eq.1 eq.2
  have cover : (rows.map (code lo))⊆slots := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
    rcases Decidable.em (proper r) with pr | pr
    · apply List.mem_append_left
      apply List.mem_map.mpr
      have br := bounds r hr
      refine ⟨(r.signedValue-lo).toNat,List.mem_range.mpr (by omega),?_⟩
      simp [code,pr]
    · apply List.mem_append_right
      apply List.mem_map.mpr
      have d := degenerate r hr pr
      refine ⟨(r.z,r.signedValue.toNat),?_,by simp [code,pr]⟩
      exact List.mem_flatMap.mpr ⟨r.z,d.1,List.mem_map.mpr ⟨_,d.2,rfl⟩⟩
  simpa only [slots,List.length_map,List.length_append,List.length_range,length_product]
    using dc.length_le_of_subset cover

end Erdos41.TranslatedRankClearance
#print axioms Erdos41.TranslatedRankClearance.proper_injective
#print axioms Erdos41.TranslatedRankClearance.interval_capacity
