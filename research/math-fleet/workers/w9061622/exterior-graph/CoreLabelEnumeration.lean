module

public import ExteriorGraphTransfer
public import IntegerMatrixAction

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem list_mono {A : Type} (xs : List A) {f g : A → Nat} (h : ∀ i, f i≤g i) :
    onList f xs≤onList g xs := by
  induction xs with
  | nil => simp [onList]
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem sum_mono' {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i≤g i) : finiteSum f≤finiteSum g :=
  list_mono _ h

private theorem pick {n : Nat} (i : Fin n) (c : Nat) :
    finiteSum (fun j => if j=i then c else 0)=c := by
  calc _ = finiteSum (fun j => c*(if j=i then 1 else 0)) := by
             apply sum_congr
             intro j
             split <;> simp_all
       _ = _ := by rw [sum_scale,sum_delta,Nat.mul_one]

private theorem term_le {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i≤finiteSum f := by
  rw [←pick i (f i)]
  apply sum_mono'
  intro j
  split <;> simp_all

private theorem two_terms {n : Nat} (f : Fin n → Nat) {i j : Fin n} (different : i≠j) :
    f i+f j≤finiteSum f := by
  calc _ = finiteSum (fun k => (if k=i then f i else 0)+(if k=j then f j else 0)) := by
             rw [sum_add,pick,pick]
       _ ≤ _ := by
             apply sum_mono'
             intro k
             by_cases hi : k=i
             · subst k; simp [different]
             · by_cases hj : k=j <;> simp [hi,hj,Ne.symm different]

private def fiberRow (F : Family p s q) (u : Fin (4*p)) (i : Fin p) :=
  finiteSum (fun j => if u=F.label i j then 1 else 0)

private def fiber (F : Family p s q) (u : Fin (4*p)) := finiteSum (fiberRow F u)

private theorem member (F : Family p s q) (i : Fin p) (j : Fin 4) :
    1≤fiberRow F (F.label i j) i := by
  have le := term_le (fun z => if F.label i j=F.label i z then 1 else 0) j
  simpa [fiberRow] using le

private theorem all_fibers_one (F : Family p s q) (v : Fin (4*p)) : fiber F v=1 := by
  have positive (u : Fin (4*p)) : 1≤fiber F u := by
    obtain ⟨i,j,rfl⟩ := F.cover u
    exact Nat.le_trans (member F i j) (term_le (fiberRow F _) i)
  have total : finiteSum (fiber F)=4*p := by
    unfold fiber fiberRow
    rw [sum_swap]
    calc _ = finiteSum (fun _ : Fin p => 4) := by
               apply sum_congr
               intro i
               rw [sum_swap]
               calc _ = finiteSum (fun _ : Fin 4 => 1) := sum_congr (fun j => sum_delta (F.label i j))
                    _ = 4 := by rw [sum_const]
         _ = _ := by rw [sum_const,Nat.mul_comm]
  have split (u : Fin (4*p)) : fiber F u=(fiber F u-1)+1 := by have := positive u; omega
  rw [sum_congr split,sum_add,sum_const,Nat.mul_one] at total
  have le := term_le (fun u => fiber F u-1) v
  have pos := positive v
  omega

/-- Global injectivity follows from coverage by exactly 4p labels. -/
theorem core_label_injective (F : Family p s q) {i k : Fin p} {j l : Fin 4}
    (eq : F.label i j=F.label k l) : i=k ∧ j=l := by
  by_cases ik : i=k
  · subst k; exact ⟨rfl,F.injective i eq⟩
  have a := member F i j
  have b := member F k l
  rw [←eq] at b
  have tot : fiberRow F (F.label i j) i+fiberRow F (F.label i j) k ≤1 :=
    Nat.le_trans (two_terms _ ik) (Nat.le_of_eq (all_fibers_one F _))
  omega

/-- Sum over the p component labels and their four vertices, or over the
actual core vertices directly. The chart is an exact enumeration. -/
theorem core_label_reindex (F : Family p s q) (f : Fin (4*p) → Nat) :
    finiteSum (fun i => finiteSum (fun j => f (F.label i j)))=finiteSum f := by
  let term (i : Fin p) (j : Fin 4) (u : Fin (4*p)) := f u*(if u=F.label i j then 1 else 0)
  have atLabel (i : Fin p) (j : Fin 4) : finiteSum (term i j)=f (F.label i j) := by
    calc _ = finiteSum (fun u => if u=F.label i j then f (F.label i j) else 0) := by
               apply sum_congr
               intro u
               by_cases h : u=F.label i j <;> simp [term,h]
         _ = _ := pick _ _
  have atVertex (u : Fin (4*p)) : finiteSum (fun i => finiteSum (fun j => term i j u))=f u := by
    calc _ = finiteSum (fun i => f u*fiberRow F u i) := sum_congr (fun i => sum_scale _ _)
         _ = _ := by rw [sum_scale]; change f u*fiber F u=f u; rw [all_fibers_one,Nat.mul_one]
  calc _ = finiteSum (fun i => finiteSum (fun j => finiteSum (term i j))) :=
             sum_congr (fun i => sum_congr (fun j => (atLabel i j).symm))
       _ = finiteSum (fun i => finiteSum (fun u => finiteSum (fun j => term i j u))) :=
             sum_congr (fun i => sum_swap _)
       _ = finiteSum (fun u => finiteSum (fun i => finiteSum (fun j => term i j u))) := sum_swap _
       _ = _ := sum_congr atVertex

/-- The same reindexing for signed vectors in the spectral argument. -/
theorem core_label_isum (F : Family p s q) (f : Fin (4*p) → Int) :
    isum (fun i => isum (fun j => f (F.label i j)))=isum f := by
  let term (i : Fin p) (j : Fin 4) (u : Fin (4*p)) := f u*((if u=F.label i j then 1 else 0 : Nat) : Int)
  have atLabel (i : Fin p) (j : Fin 4) : isum (term i j)=f (F.label i j) := by
    calc _ = isum (fun u => if u=F.label i j then f (F.label i j) else 0) := by
               apply isum_congr
               intro u
               by_cases h : u=F.label i j <;> simp [term,h]
         _ = _ := isum_delta _ _
  have atVertex (u : Fin (4*p)) : isum (fun i => isum (fun j => term i j u))=f u := by
    calc _ = isum (fun i => f u*(fiberRow F u i : Int)) := by
               apply isum_congr
               intro i
               unfold term fiberRow
               rw [isum_scale,←isum_cast]
         _ = _ := by rw [isum_scale,←isum_cast]; change f u*(fiber F u : Int)=f u; rw [all_fibers_one]; simp
  calc _ = isum (fun i => isum (fun j => isum (term i j))) :=
             isum_congr (fun i => isum_congr (fun j => (atLabel i j).symm))
       _ = isum (fun i => isum (fun u => isum (fun j => term i j u))) :=
             isum_congr (fun i => isum_swap _)
       _ = isum (fun u => isum (fun i => isum (fun j => term i j u))) := isum_swap _
       _ = _ := isum_congr atVertex

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.core_label_injective
#print axioms Erdos552.ExteriorGraph.core_label_reindex
#print axioms Erdos552.ExteriorGraph.core_label_isum
