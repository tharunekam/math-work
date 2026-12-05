import PivotTrace

/-! A zero-trace idempotent on p coordinates with vanishing column sums in
characteristic p must vanish. Off-diagonal pivots count all nonzero rank. -/
namespace Ramsey552.PrimePivot
open Lean.Grind PivotTrace
variable {F I : Type} [CommRing F] [DecidableEq I]

theorem marker (t : List I) (x : I) (c : F) (unique : t.Nodup) (present : x∈t) :
    total t (fun i=>if i=x then c else 0)=c := by
  induction t with
  | nil => simp at present
  | cons a t ih =>
    obtain ⟨absent,nd⟩:=List.nodup_cons.mp unique
    rcases List.mem_cons.mp present with ax|inside
    · subst a
      have zero (l : List I) (miss:x∉l) : total l (fun i=>if i=x then c else 0)=0 := by
        induction l with
        | nil => rfl
        | cons j l ih =>
          have ne:j≠x:=fun e=>miss (by simp [e])
          have m:x∉l:=fun h=>miss (List.mem_cons_of_mem j h)
          simp only [total,ne,if_false,ih m];grind +ring
      simp only [total,if_true,zero t absent];grind +ring
    · have ne:a≠x:=fun e=>absent (e.symm ▸ inside)
      simp only [total,ne,if_false,ih nd inside];grind +ring

theorem zero_projection (unit : ∀x:F,x≠0→∃y,x*y=1) (t : List I) (unique : t.Nodup)
    (cover : ∀i,i∈t) (x : I) (ch : ∀m:Nat,0<m→m<t.length→(OfNat.ofNat m : F)≠0)
    (E : Matrix I F) (idem : ∀i j,mul t E E i j=E i j)
    (mass : ∀j,total t (fun i=>E i j)=0) (tr : trace t E=0) : ∀i j,E i j=0 := by
  classical
  let rec peel (s : List I) (B : Matrix I F) (id : ∀i j,mul t B B i j=B i j)
      (col : ∀j,total t (fun i=>B i j)=0)
      (supp : ∀i,i≠x→i∉s→∀j,B i j=0) :
      ∃m:Nat, m≤s.length ∧ trace t B=(OfNat.ofNat m : F) ∧ ((∀i j,B i j=0) ∨ 0<m) := by
    by_cases zero : ∀i j,B i j=0
    · refine ⟨0,by omega,?_,Or.inl zero⟩
      unfold trace;rw [congr t (fun i=>zero i i),zeros]
    · have pivot : ∃i j,i≠x ∧ B i j≠0 := by
        apply Classical.byContradiction;intro no
        apply zero;intro i j
        have other (a : I) (a0:a≠x) : B a j=0 := Classical.byContradiction (fun n=>no ⟨a,j,a0,n⟩)
        by_cases same:i=x
        · subst i
          have ex (a : I) : B a j=if a=x then B x j else 0 := by
            by_cases eq:a=x <;> simp [eq,other]
          have ct:=col j
          rwa [congr t ex,marker t x _ unique (cover x)] at ct
        · exact other i same
      obtain ⟨i,j,ix,dij⟩:=pivot
      obtain ⟨w,inv⟩:=unit _ dij
      have member:i∈s:=Classical.byContradiction (fun no=>dij (supp i ix no j))
      let C : Matrix I F:=fun a b=>B a b-B a j*w*B i b
      have id' (a b : I) : mul t C C a b=C a b := by
        have ex (v : I) : C a v*C v b=1*(B a v*B v b)+(-(B a j*w))*(B i v*B v b)+
            (-(w*B i b))*(B a v*B v j)+(B a j*w*w*B i b)*(B i v*B v j) := by
          dsimp [C];grind +ring
        unfold mul;rw [congr t ex,linear]
        change 1*mul t B B a b+_*mul t B B i b+_*mul t B B a j+_*mul t B B i j=_
        rw [id,id,id,id]
        dsimp [C];grind +ring
      have col' (b : I) : total t (fun a=>C a b)=0 := by
        have ex (a : I) : C a b=1*B a b+(-(w*B i b))*B a j+0*(0:F)+0*0 := by
          dsimp [C];grind +ring
        rw [congr t ex,linear,col,col];grind +ring
      have supp' (a : I) (ax:a≠x) (no:a∉s.erase i) (b : I) : C a b=0 := by
        by_cases eq:a=i
        · subst a;dsimp [C];grind +ring
        · have outside:a∉s:=fun h=>no ((List.mem_erase_of_ne eq).mpr h)
          dsimp [C];rw [supp a ax outside b,supp a ax outside j];grind +ring
      obtain ⟨m,bd,tc,_⟩:=peel (s.erase i) C id' col' supp'
      have ex (a : I) : C a a=1*B a a+(-w)*(B i a*B a j)+0*(0:F)+0*0 := by
        dsimp [C];grind +ring
      unfold trace at tc ⊢
      rw [congr t ex,linear] at tc
      change 1*total t (fun a=>B a a)+(-w)*mul t B B i j+_+_=(OfNat.ofNat m : F) at tc
      rw [id] at tc
      refine ⟨m+1,?_,?_,Or.inr (by omega)⟩
      · rw [List.length_erase_of_mem member] at bd;have pn:=List.length_pos_of_mem member;omega
      · rw [Semiring.ofNat_succ];grind +ring
    termination_by s.length
    decreasing_by rw [List.length_erase_of_mem member];have pn:=List.length_pos_of_mem member;omega
  obtain ⟨m,bd,te,zero|positive⟩:=peel (t.erase x) E idem mass
    (fun i ix out=>False.elim (out ((List.mem_erase_of_ne ix).mpr (cover i))))
  · exact zero
  · rw [List.length_erase_of_mem (cover x)] at bd
    have bound : m<t.length := by have:=List.length_pos_of_mem (cover x);omega
    exact (ch m positive bound (te.symm.trans tr)).elim

#print axioms zero_projection
end Ramsey552.PrimePivot
