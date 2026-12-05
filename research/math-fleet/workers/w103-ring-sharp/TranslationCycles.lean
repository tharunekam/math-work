import TranslationBlocks

/-! The three-orbit and one-orbit cases of the translation partition,
proved on the finite label set without group-theoretic imports. -/
namespace Ramsey552.TranslationCycles
open TranslationBlocks

private theorem three : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2 := by decide

def move {A : Type u} (f:A→A) (a : Fin 3) (x : A) :=
  if a=0 then x else if a=1 then f x else f (f x)

private def orbit {A : Type u} (f:A→A) (x:A) := [x,f x,f (f x)]

private theorem member {A : Type u} (f:A→A) (a:Fin 3) (x:A) : move f a x ∈ orbit f x := by
  rcases three a with rfl|rfl|rfl <;> simp [move,orbit]

private theorem compose {A : Type u} (f:A→A) (period:∀ x,f (f (f x))=x) (a b:Fin 3) (x:A) :
    move f a (move f b x)=move f (a+b) x := by
  rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;>
    simp +decide [move,period]

private theorem invert_step {A : Type u} (f:A→A) (period:∀ x,f (f (f x))=x) (a:Fin 3) (x:A) :
    ∃ b,move f b (move f a x)=x := by
  rcases three a with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨2,period x⟩
  · exact ⟨1,period x⟩

private theorem center_mem {A : Type u} (f:A→A) (period:∀ x,f (f (f x))=x) {a b:Fin 3} {x y:A}
    (eq:move f a x=move f b y) : x∈orbit f y := by
  obtain ⟨c,h⟩:=invert_step f period a x
  rw [←h,eq,compose f period]
  exact member _ _ _

private theorem at_center {A : Type u} (f:A→A) (period:∀ x,f (f (f x))=x)
    (nofix:∀ x,f x≠x) (x:A) {a b : Fin 3} (eq:move f a x=move f b x) : a=b := by
  have double : f (f x)≠x := fun h=>nofix x ((congrArg f h).symm.trans (period x))
  rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;>
    first | rfl | exact False.elim (nofix _ eq) | exact False.elim (nofix _ eq.symm)
          | exact False.elim (double eq) | exact False.elim (double eq.symm)

private theorem outside (xs : List (Fin 9)) (short:xs.length<9) : ∃ x,x∉xs := by
  apply Classical.byContradiction
  intro none
  have full : ∀ x : Fin 9,x∈xs := fun x=>Classical.byContradiction (fun h=>none ⟨x,h⟩)
  have too:=(List.nodup_finRange 9).length_le_of_subset (l₂:=xs) (fun x _=>full x)
  simp only [List.length_finRange] at too
  omega

/-- A fixed-point-free translation of period three on nine labels provides
three disjoint cycles. Its three consecutive positions per cycle enumerate
all nine labels injectively. -/
theorem period_three (f:Fin 9→Fin 9) (period:∀ x,f (f (f x))=x) (nofix:∀ x,f x≠x) :
    ∃ base:Fin 3→Fin 9,∀ i j : Fin 9,
      move f (digit i) (base (part i))=move f (digit j) (base (part j))→i=j := by
  obtain ⟨b,hb⟩:=outside (orbit f 0) (by simp [orbit])
  obtain ⟨c,hc⟩:=outside (orbit f 0 ++ orbit f b) (by simp [orbit])
  have hc0 : c∉orbit f 0 := fun h=>hc (List.mem_append_left _ h)
  have hcb : c∉orbit f b := fun h=>hc (List.mem_append_right _ h)
  let base (a : Fin 3) := if a=0 then 0 else if a=1 then b else c
  have distinct {a d:Fin 3} {m n:Fin 3} (e:move f m (base a)=move f n (base d)) : a=d := by
    rcases three a with rfl|rfl|rfl <;> rcases three d with rfl|rfl|rfl <;>
      first | rfl | exact False.elim (hb (center_mem f period e)) | exact False.elim (hb (center_mem f period e.symm))
            | exact False.elim (hc0 (center_mem f period e)) | exact False.elim (hc0 (center_mem f period e.symm))
            | exact False.elim (hcb (center_mem f period e)) | exact False.elim (hcb (center_mem f period e.symm))
  refine ⟨base,?_⟩
  intro i j e
  have p:=distinct e
  apply index_distinct p
  rw [p] at e
  exact at_center _ period nofix _ e

/-- A single nine-cycle supplies the three consecutive blocks starting at
positions zero, three and six. -/
theorem period_nine {A : Type u} (f:A→A) (seq:Fin 9→A) (inj:∀ i j,seq i=seq j→i=j)
    (next:∀ i j:Fin 9,j.val=i.val+1→f (seq i)=seq j) :
    ∃ base:Fin 3→A,∀ i j : Fin 9,
      move f (digit i) (base (part i))=move f (digit j) (base (part j))→i=j := by
  let ix (a : Fin 3) : Fin 9 := ⟨3*a.val,by have:=a.isLt;omega⟩
  let base (a:Fin 3):=seq (ix a)
  have value (i : Fin 9) : move f (digit i) (base (part i))=seq i := by
    have bound:=i.isLt
    have val:(part i).val=i.val/3:=rfl
    have off:(digit i).val=i.val%3:=rfl
    rcases three (digit i) with h|h|h
    · rw [h];change seq (ix (part i))=seq i
      apply congrArg seq
      apply Fin.ext
      have hd:=congrArg Fin.val h
      change i.val%3=0 at hd
      change 3*(i.val/3)=i.val
      omega
    · rw [h];apply next
      have hd:=congrArg Fin.val h
      change i.val%3=1 at hd
      change i.val=3*(i.val/3)+1
      omega
    · rw [h]
      let m:Fin 9:=⟨3*(i.val/3)+1,by
        have hd:=congrArg Fin.val h
        change i.val%3=2 at hd
        omega⟩
      change f (f (seq (ix (part i))))=seq i
      rw [next (ix (part i)) m rfl]
      apply next
      have hd:=congrArg Fin.val h
      change i.val%3=2 at hd
      change i.val=3*(i.val/3)+1+1
      omega
  exact ⟨base,fun i j e=>inj i j ((value i).symm.trans (e.trans (value j)))⟩

#print axioms period_three
#print axioms period_nine
end Ramsey552.TranslationCycles
