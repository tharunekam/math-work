import E19Transpose

namespace E19Unordered
open E19MaskKey E19Transpose

def sameIncidence (f : Nat → Nat) (m n : Nat) := ∀ x, m.testBit x = n.testBit (f x)

def Equivalent (w : Nat) (left right : List Nat) : Prop :=
  ∃ f g : Nat → Nat, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
    (∀ x, w ≤ x → f x = x) ∧
    (∀ m ∈ left, ∃ n ∈ right, sameIncidence f m n) ∧
    (∀ n ∈ right, ∃ m ∈ left, sameIncidence f m n)

theorem trans {w : Nat} {a b c : List Nat} (ab : Equivalent w a b) (bc : Equivalent w b c) :
    Equivalent w a c := by
  obtain ⟨f,g,gf,fg,fixf,forward,backward⟩ := ab
  obtain ⟨u,v,vu,uv,fixu,next,prev⟩ := bc
  have merge {i j k} (ij : sameIncidence f i j) (jk : sameIncidence u j k) : sameIncidence (u ∘ f) i k :=
    fun x => (ij x).trans (jk (f x))
  refine ⟨u ∘ f,g ∘ v,?_,?_,?_,?_,?_⟩
  · intro x; simp [Function.comp_apply,vu,gf]
  · intro x; simp [Function.comp_apply,fg,uv]
  · intro x hx; simp [Function.comp_apply,fixf x hx,fixu x hx]
  · intro i hi
    obtain ⟨j,hj,ij⟩ := forward i hi
    obtain ⟨k,hk,jk⟩ := next j hj
    exact ⟨k,hk,merge ij jk⟩
  · intro k hk
    obtain ⟨j,hj,jk⟩ := prev k hk
    obtain ⟨i,hi,ij⟩ := backward j hj
    exact ⟨i,hi,merge ij jk⟩

/-- No property of the row-order search is needed. Every visited row permutation
and every permutation of its packed columns reconstructs an equivalent family
of unordered blocks, in both directions, with the same distinguished hole. -/
theorem normalize (w : Nat) (original rows columns : List Nat) (row_order : original.Perm rows)
    (small : ∀ m ∈ original, m < 2 ^ w)
    (column_order : ((List.range w).map (fun v => key v rows)).Perm columns) :
    Equivalent w original (transpose rows.length columns) := by
  have bounded (m) (hm : m ∈ rows) := small m (row_order.mem_iff.mpr hm)
  obtain ⟨f,g,gf,fg,inc,fix⟩ := reconstruct rows w bounded columns column_order
  let model := transpose rows.length columns
  have same : model.length = rows.length := by simp [model,transpose]
  have modelBound (i) (h : i < rows.length) : i < model.length := by simpa only [same] using h
  have row (i) (hi : i < rows.length) : sameIncidence f rows[i] (model[i]'(modelBound i hi)) := by
    intro x
    have e := (inc i x)
    have hm : i < model.length := modelBound i hi
    change entry rows i x = true ↔ entry model i (f x) = true at e
    simpa only [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hm,
      Option.map_some,Option.getD_some] using Bool.eq_iff_iff.mpr e
  refine ⟨f,g,gf,fg,fix,?_,?_⟩
  · intro m hm
    obtain ⟨i,h,e⟩ := List.getElem_of_mem (row_order.mem_iff.mp hm)
    exact ⟨model[i]'(modelBound i h),List.getElem_mem _,e ▸ row i h⟩
  · intro n hn
    obtain ⟨i,h,e⟩ := List.getElem_of_mem (l := model) hn
    have hi : i < rows.length := by simpa only [same] using h
    exact ⟨rows[i],row_order.mem_iff.mpr (List.getElem_mem _),e ▸ row i hi⟩

end E19Unordered
#print axioms E19Unordered.trans
#print axioms E19Unordered.normalize
