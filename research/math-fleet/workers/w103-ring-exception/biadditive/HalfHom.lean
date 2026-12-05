import PrimeGroupSize

/-! Half-cardinality bounds for a finite abelian group endomorphism. -/
namespace Ramsey552.HalfHom
open Lean.Grind PrincipalColors FiniteGroupImages GroupScalar

variable {A:Type u}

def elements (N:Numbering A q):List A:=(List.finRange q).map N.value

private theorem all (N:Numbering A q) (x:A):x∈elements N:=
  List.mem_map.mpr ⟨N.index x,List.mem_finRange _,N.right x⟩

private theorem distinct (N:Numbering A q):(elements N).Nodup:=
  List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h eq=>h ((N.left _).symm.trans ((congrArg N.index eq).trans (N.left _)))))

private theorem onto (N:Numbering A q) (f:A→A) (inj:∀ x y,f x=f y→x=y) (y:A):∃x,f x=y := by
  apply Classical.byContradiction
  intro no
  have missing:y∉(elements N).map f:=by
    rintro found
    obtain ⟨x,_,e⟩:=List.mem_map.mp found
    exact no ⟨x,e⟩
  have unique:((elements N).map f).Nodup:=List.pairwise_map.mpr ((distinct N).imp (fun h e=>h (inj _ _ e)))
  have bound:=(List.nodup_cons.mpr ⟨missing,unique⟩).length_le_of_subset (l₂:=elements N) (fun {_} _=>all N _)
  simp at bound
  omega

private theorem one_to_one (N:Numbering A q) (f:A→A) (surj:∀ y,∃x,f x=y) :∀ x y,f x=f y→x=y := by
  let g (y:A):=Classical.choose (surj y)
  have back (y:A):f (g y)=y:=Classical.choose_spec (surj y)
  have gi (x y:A) (e:g x=g y):x=y:=(back x).symm.trans ((congrArg f e).trans (back y))
  intro x y e
  obtain ⟨a,rfl⟩:=onto N g gi x
  obtain ⟨b,rfl⟩:=onto N g gi y
  rw [back,back] at e
  exact congrArg g e

variable [IntModule A]

theorem respects (T:Morphism A) (m:Nat) (x:A):T.fn (mulNat m x)=mulNat m (T.fn x) := by
  induction m with
  | zero=>rw [GroupScalar.zero,GroupScalar.zero,T.zero]
  | succ m ih=>rw [GroupScalar.succ,T.add,ih,GroupScalar.succ]

private theorem subtract (T:Morphism A) (x y:A):T.fn (x-y)=T.fn x-T.fn y := by
  have eq:=T.add (x-y) y
  rw [show x-y+y=x from by grind] at eq
  grind

theorem kernel_nonzero (N:Numbering A q) (T:Morphism A) (missing:∃y,∀ x,T.fn x≠y):
    ∃ x:A,x≠0 ∧ T.fn x=0 := by
  apply Classical.byContradiction
  intro no
  have inj (x y:A) (e:T.fn x=T.fn y):x=y:=by
    apply Classical.byContradiction
    intro ne
    apply no
    exact ⟨x-y,fun h=>ne (by grind),by rw [subtract,e];grind⟩
  obtain ⟨y,miss⟩:=missing
  obtain ⟨x,eq⟩:=onto N T.fn inj y
  exact miss x eq

private noncomputable def lookup (ls:List A) (x:A) (h:x∈ls):Fin ls.length := Classical.choose (List.mem_iff_get.mp h)
omit [IntModule A] in
private theorem back (ls:List A) (x:A) (h:x∈ls):ls.get (lookup ls x h)=x:=Classical.choose_spec (List.mem_iff_get.mp h)

/-- A nonzero morphism has at most q/2 kernel elements. -/
theorem kernel_colors (N:Numbering A q) (T:Morphism A) (nonzero:∃ a,T.fn a≠0)
    (f:Fin t→A) (zero:∀ i,T.fn (f i)=0):
    ∃(r:Nat)(row:Fin t→Fin r),2*r≤q ∧ ∀ i j,row i=row j→f i=f j := by
  classical
  let K:=(elements N).filter (fun x=>decide (T.fn x=0))
  have mem (x:A):x∈K↔T.fn x=0:=by simp [K,all]
  have nd:K.Nodup:=(distinct N).filter _
  obtain ⟨a,active⟩:=nonzero
  let sh (x:A):=x+a
  have si {x y:A} (h:sh x=sh y):x=y:=by unfold sh at h;grind
  have disjoint:(K++K.map sh).Nodup := by
    refine List.pairwise_append.mpr ⟨nd,List.pairwise_map.mpr (nd.imp (fun h e=>h (si e))),?_⟩
    intro x hx y hy eq
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hy
    have h0:=(mem x).mp hx
    have hz0:=(mem z).mp hz
    change x=z+a at eq
    rw [eq,T.add,hz0] at h0
    exact active (by grind)
  have bound:=disjoint.length_le_of_subset (l₂:=elements N) (fun {_} _=>all N _)
  simp only [List.length_append,List.length_map,elements,List.length_finRange] at bound
  let row (i:Fin t):=lookup K (f i) ((mem _).mpr (zero i))
  exact ⟨_,row,by omega,fun i j e=>(back _ _ _).symm.trans ((congrArg K.get e).trans (back _ _ _))⟩

/-- A morphism with nontrivial kernel takes at most q/2 different values. -/
theorem image_colors (N:Numbering A q) (two:2≤q) (T:Morphism A) {z:A} (nz:z≠0) (killed:T.fn z=0):
    ∃(s:Nat)(col:A→Fin s),2*s≤q ∧ ∀ x y,col x=col y→T.fn x=T.fn y := by
  by_cases active:∃a,T.fn a≠0
  · have missing:∃y,∀ x,T.fn x≠y:=by
      apply Classical.byContradiction
      intro no
      have surj (y:A):∃x,T.fn x=y:=Classical.byContradiction (fun absent=>no ⟨y,fun x e=>absent ⟨x,e⟩⟩)
      exact nz (one_to_one N T.fn surj z 0 (killed.trans T.zero.symm))
    obtain ⟨r,s,_,col,size,hr,_,_,im⟩:=FiniteGroupImages.factors N T active missing
    have h:=Nat.mul_le_mul_right s hr
    exact ⟨s,col,by omega,im⟩
  · have allzero (x:A):T.fn x=0:=Classical.byContradiction (fun h=>active ⟨x,h⟩)
    exact ⟨1,fun _=>0,by omega,fun x y _=>(allzero x).trans (allzero y).symm⟩

def difference (T U:Morphism A):Morphism A where
  fn x:=T.fn x-U.fn x
  zero:=by rw [T.zero,U.zero];grind
  add x y:=by rw [T.add,U.add];grind

#print axioms kernel_nonzero
#print axioms kernel_colors
#print axioms image_colors
end Ramsey552.HalfHom
