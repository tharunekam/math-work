import Regular14EqualityTransfer
import Regular14EqualityCatalogue
import Regular14EqualityOrder
import Regular14ObservedLine

namespace Erdos132.RegularFourteenEqualityGeometry

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenPinSound RegularFourteenRows
open RegularFourteenPhysicalRows RegularFourteenEqualityField RegularFourteenEqualityTable
open RegularFourteenEqualityOrder RegularFourteenEqualityTransfer
open scoped Classical

private noncomputable abbrev g := RegularFourteenOffsets.generator
private noncomputable abbrev h := H true
private noncomputable abbrev V := atValue g h

private theorem h2 : h^2=2+g := by
  have eq := (H_square true).symm
  simpa [RegularFourteenCoreCounts.scale,edgeScale,value] using eq

private theorem coeffs : ∀v : Bool,∀i : Index v,
    lbl (bit v) i.val=if v then
      (constant 0,RegularFourteenCoreCounts.vAt v i.val) else
      embed (RegularFourteenCoreCounts.vAt v i.val) := by decide +kernel

theorem coeff_value (v : Bool) (i : Index v) :
    V (lbl (bit v) i.val)=H v*value g (RegularFourteenCoreCounts.vAt v i.val) := by
  rw [coeffs]
  cases v <;> simp [V,atValue,embed,H,value_constant]

private theorem old_not_one : (1 : ℝ)∉O := by
  intro oldMember
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp oldMember
  have cert := (show ∀i : Fin 7,(sub (old i.val) (constant 1)).norm≠0 by decide +kernel) i
  exact value_ne_of_norm generator_cubic cert (by
    rw [value_sub,value_constant,show value g (old i.val)=1 from eq]
    norm_num)

theorem existence (D : Finset ℝ) (cap : D.card≤14) (v : Bool) {b : ℝ} (bn : b≠0)
    (oldD : O⊆D) (rowD : P v b⊆D) (one : (1:ℝ)∈D) :
    ∃k : Index v,∃j : Fin 8,b^2=V (lbl (bit v) k.val)*b+V (coeff j.val) := by
  classical
  let O' := insert 1 O
  have ex : ((P v b)∩O').Nonempty := by
    by_contra none
    have dis : Disjoint (P v b) O' := Finset.disjoint_left.mpr (fun x p o => none ⟨x,Finset.mem_inter.mpr ⟨p,o⟩⟩)
    have count := Finset.card_le_card (Finset.union_subset rowD (Finset.insert_subset one oldD))
    rw [Finset.card_union_of_disjoint dis,Finset.card_insert_of_notMem old_not_one,oCard,pCard v bn] at count
    cases v <;> simp at count <;> omega
  obtain ⟨r,hr⟩ := ex
  obtain ⟨hp,ho⟩ := Finset.mem_inter.mp hr
  obtain ⟨k,_,e⟩ := Finset.mem_image.mp hp
  rcases Finset.mem_insert.mp ho with er|eo
  · refine ⟨k,7,?_⟩
    rw [coeff_value]
    have y : V (coeff 7)=0 := by norm_num [coeff,V,at_const]
    rw [show (7:Fin 8).val=7 by decide,y]
    unfold spokeLength at e
    rw [er] at e
    linear_combination e
  · obtain ⟨i,_,ir⟩ := Finset.mem_image.mp eo
    let j : Fin 8 := ⟨i.val,by omega⟩
    refine ⟨k,j,?_⟩
    have ij : i.val≠7 := by have := i.isLt;omega
    have old : V (coeff j.val)=oldLength i.val-1 := by
      simp only [j,coeff,if_neg ij,V,at_sub,at_embed,at_const,Int.cast_one]
      rfl
    rw [coeff_value,old]
    unfold spokeLength at e
    linear_combination e-ir

private theorem list_formula (q d : Elem) (v : Nat) (s : Triple) :
    listAt q d v s=expr q d v++(offsets s).map (sec q d) := rfl

private theorem inside {s : Triple} (bounds : ∀i∈offsets s,i<7) (q d : Elem) (v : Nat) :
    ∀x∈listAt q d v s,x∈pool q d v := by
  intro x hx
  rw [list_formula] at hx
  rcases List.mem_append.mp hx with aa|zz
  · exact List.mem_append_left _ aa
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp zz
    exact List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_range.mpr (bounds k hk),rfl⟩)

private theorem represented {i j k : Fin 14} (ij : i<j) (jk : j<k) :
    ∃s : Triple,(s,normal (i.val,j.val,k.val))∈triples.zip keys ∧ s∈triples ∧
    ∀x∈offsets s,x<7 ∧ x∈offsets (i.val,j.val,k.val) := by
  have row : atRow i j k=true := by
    fin_cases i <;> first | exact rep_0 j k | exact rep_1 j k | exact rep_2 j k | exact rep_3 j k |
      exact rep_4 j k | exact rep_5 j k | exact rep_6 j k | exact rep_7 j k |
      exact rep_8 j k | exact rep_9 j k | exact rep_10 j k | exact rep_11 j k |
      exact rep_12 j k | exact rep_13 j k
  rcases Bool.or_eq_true_iff.mp row with bad|covers
  · exact False.elim ((of_decide_eq_true bad) ⟨ij,jk⟩)
  obtain ⟨⟨s,c⟩,inc,ok⟩ := List.any_eq_true.mp covers
  obtain ⟨r,good⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,member⟩ := of_decide_eq_true r
  refine ⟨s,by simpa only [e] using inc,member,?_⟩
  intro x hx
  obtain ⟨xsmall,used⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good x hx)
  exact ⟨of_decide_eq_true xsmall,by simpa using used⟩

private theorem realized_forms (D : Finset ℝ) (v : Bool) (b : ℝ) (k : Index v) (j : Fin 8)
    (rel : b^2=V (lbl (bit v) k.val)*b+V (coeff j.val)) (s : Triple)
    (oldD : O⊆D) (center : (1:ℝ)∈D) (radius : b^2∈D) (angles : P v b⊆D)
    (edges : ∀i∈offsets s,oldLength i*b^2∈D) :
    ∀x∈listAt (lbl (bit v) k.val) (coeff j.val) (bit v) s,evaluate g h b x∈D := by
  let q := lbl (bit v) k.val
  let d := coeff j.val
  have base := rel
  change b^2=V q*b+V d at base
  intro x hx
  rw [list_formula] at hx
  rcases List.mem_append.mp hx with a|link
  · rcases List.mem_append.mp a with oldOrCenter|angleMem
    · rcases List.mem_append.mp oldOrCenter with old|other
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp old
        have pos := oldD (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i,List.mem_range.mp hi⟩:Fin 7)))
        simpa [evaluate,at_embed,at_const,oldLength] using pos
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at other
        rcases other with rfl|rfl
        · simpa [evaluate,at_const] using center
        · change V d+b*V q∈D
          rw [show V d+b*V q=b^2 by linear_combination -base]
          exact radius
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp angleMem
      have bound := List.mem_range.mp hl
      have small : l<(if v then 7 else 8) := by cases v <;> simpa [bit] using bound
      let u : Index v := ⟨l,small⟩
      have inc : spokeLength v b l∈P v b := Finset.mem_image_of_mem _ (Finset.mem_univ u)
      convert angles inc using 1
      change V (eadd (econst 1) d)+b*V (esub q (lbl (bit v) l))=spokeLength v b l
      rw [at_add,at_const,at_sub,show V (lbl (bit v) l)=_ from coeff_value v u]
      unfold spokeLength
      push_cast
      linear_combination -base
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp link
    convert edges i hi using 1
    change V (emul (embed (old i)) d)+b*V (emul (embed (old i)) q)=oldLength i*b^2
    rw [at_mul generator_cubic h2,at_mul generator_cubic h2,at_embed]
    change oldLength i*V d+b*(oldLength i*V q)=oldLength i*b^2
    linear_combination -(oldLength i)*base

theorem classify_triplet (D : Finset ℝ) (cap : D.card≤14) (v : Bool) (b : ℝ) (bn : b≠0)
    (i j k : Fin 14) (ij : i<j) (jk : j<k) (old : O⊆D) (center : (1:ℝ)∈D)
    (radius : b^2∈D) (angles : P v b⊆D)
    (edges : ∀l∈offsets (i.val,j.val,k.val),oldLength l*b^2∈D) :
    Classified g h b (bit v) (normal (i.val,j.val,k.val)) := by
  obtain ⟨u,t,eq⟩ := existence D cap v bn old angles center
  obtain ⟨s,listed,member,fit⟩ := represented ij jk
  apply classified generator_cubic h2 (bit v) u.val t.val eq s _ listed member
    (inside (fun l hl => (fit l hl).1) _ _ _) D cap
  · exact realized_forms D v b u t eq s old center radius angles
      (fun l hl => edges l (fit l hl).2)
  · exact all_checked v u t

#print axioms coeff_value
#print axioms existence
#print axioms classify_triplet

end Erdos132.RegularFourteenEqualityGeometry
