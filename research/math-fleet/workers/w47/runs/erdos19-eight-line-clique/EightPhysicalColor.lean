import EightModelIsomorphism
import E19PackedSound

namespace Erdos19.EightSearch
open E19Seven E19Certificate

private theorem in_order (masks order : List Nat) (eight : masks.length=8)
    (per : order.Perm (List.range 8)) :
    (order.map fun j => masks[j]!).Perm masks := by
  have base : (List.range masks.length).map (fun j => masks[j]!)=masks := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [getElem!_pos _ i h2]
  have perm:=per.map (fun j => masks[j]!)
  rw [←eight,base] at perm
  exact perm

/-- Equality of point membership for the ordered eight lines identifies
the whole large-line family, including its canonical unordered presentation. -/
theorem large_family_form {L : Family} (label : Fin 8 ≃ ↥(large L))
    (inc : Nat → Nat → Bool)
    (read : ∀ i : Fin 8,∀ p : Point,inc i.val p.val=true ↔ p∈(label i).val)
    (masks order : List Nat) (eight : masks.length=8) (per : order.Perm (List.range 8))
    (e : Point ≃ Point)
    (lines : ∀ i : Fin 8,∀ p : Point,inc i.val p.val=true ↔
      ((order.map fun j => masks[j]!)[i.val]!).testBit (e p).val=true) :
    (large L).image (fun block => block.map e.toEmbedding)=E19MaskTable.canon masks := by
  classical
  let ordered:=order.map fun j => masks[j]!
  have same : ordered.Perm masks:=in_order masks order eight per
  have len : ordered.length=8 := same.length_eq.trans eight
  have each (i : Fin 8) : (label i).val.map e.toEmbedding=decode (ordered[i.val]!) := by
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(lines i q).mp ((read i q).mpr hq)⟩
    · intro h
      have b : ordered[i.val]!.testBit (e (e.symm p)).val=true := by
        simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp h).2
      exact Finset.mem_map.mpr ⟨e.symm p,(read i _).mp ((lines i _).mpr b),e.apply_symm_apply p⟩
  ext t
  constructor
  · intro ht
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp ht
    let i:=label.symm ⟨b,hb⟩
    have eq : (label i).val=b := congrArg Subtype.val (label.apply_symm_apply ⟨b,hb⟩)
    have index : i.val<ordered.length := by rw [len]; exact i.isLt
    have omem : ordered[i.val]!∈ordered := by
      rw [getElem!_pos _ i.val index]
      exact List.getElem_mem index
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨_,same.mem_iff.mp omem,?_⟩
    rw [←eq]
    exact (each i).symm
  · intro ht
    obtain ⟨m,hm,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    obtain ⟨j,jlt,atj⟩:=List.mem_iff_getElem.mp (same.mem_iff.mpr hm)
    let i : Fin 8:=⟨j,by omega⟩
    apply Finset.mem_image.mpr
    refine ⟨(label i).val,(label i).property,?_⟩
    rw [each]
    have value : ordered[i.val]! = m := by
      change ordered[j]! = m
      rw [getElem!_pos _ j jlt]
      exact atj
    rw [value]

/-- The inspected finite census yields exactly the 13-color conclusion in
the registered Erdős 19 statement for eight-row inputs with a labelled six-clique. -/
theorem color_registered_eight {L : Family} (label : Fin 8 ≃ ↥(large L)) (inc : Nat → Nat → Bool)
    (read : ∀ i : Fin 8,∀ p : Point,inc i.val p.val=true ↔ p∈(label i).val)
    (minimum : ∀ a∈L,2≤a.card)
    (linear : ∀ a∈L,∀ b∈L,a≠b → (a∩b).card≤1)
    (meet : ∀ i j : Nat,i<j → j<6 → ∃ p∈List.range 13,inc i p=true ∧ inc j p=true)
    (earlier : ∀ i j : Nat,i<j → j<8 → ∀ x∈List.range 13,∀ y∈List.range 13,
      inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (sizes : ∀ i : Fin 8,3≤(List.range 13).countP (inc i.val) ∧ (List.range 13).countP (inc i.val)≤5)
    (full : ∀ p∈List.range 13,∃ i,i<8 ∧ inc i p=true)
    (budget : ((earlierSizes (List.range 13) inc).map cost).sum+cost ((List.range 13).countP (inc 6))+
      cost ((List.range 13).countP (inc 7))≤23) :
    ∃ c : L → Fin 13, ∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B := by
  obtain ⟨idx,masks,order,present,per,aligned⟩:=registered_eight_models (List.range 13) inc
    List.nodup_range List.length_range meet earlier sizes full budget
  obtain ⟨e,transport⟩:=model_incidence_isomorphism inc masks order aligned
  obtain ⟨k,code,cap,good⟩:=catalogue_packed_entry present
  exact E19Packed.coloring_of_packed k cap (masks,code) good e.toEmbedding
    (large_family_form label inc read masks order (catalogue_model_length present) per e transport)
    minimum linear

#print axioms color_registered_eight
end Erdos19.EightSearch
