import FiniteGroupImages

/-! Scalar endomorphisms and the exponent of a finite additive group. -/
namespace Ramsey552.GroupScalar
open Lean.Grind PrincipalColors FiniteGroupImages

variable {A:Type u} [IntModule A]

def mulNat (n:Nat) (x:A):A := (n:Int) • x

theorem zero (x:A):mulNat 0 x=0 := IntModule.zero_zsmul _
theorem one (x:A):mulNat 1 x=x := IntModule.one_zsmul _
theorem add (n m:Nat) (x:A):mulNat (n+m) x=mulNat n x+mulNat m x := by
  unfold mulNat;rw [Int.natCast_add,IntModule.add_zsmul]
theorem times (n m:Nat) (x:A):mulNat (n*m) x=mulNat n (mulNat m x) := by
  unfold mulNat;rw [Int.natCast_mul,IntModule.mul_zsmul]
theorem distribute (n:Nat) (x y:A):mulNat n (x+y)=mulNat n x+mulNat n y :=
  IntModule.zsmul_add _ _ _
theorem on_zero (n:Nat):mulNat n (0:A)=0 := by
  have h:=distribute n (0:A) 0
  rw [show (0:A)+0=0 from by grind] at h
  grind
theorem succ (n:Nat) (x:A):mulNat (n+1) x=mulNat n x+x := by rw [add,one]
def morphism (n:Nat):Morphism A := ⟨mulNat n,on_zero n,distribute n⟩

omit [IntModule A] in
theorem least {P:Nat→Prop} {bound:Nat} (at_bound:P bound):∃ n,P n∧∀ j,P j→n≤j := by
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
    by_cases smaller:∃ j,j<bound∧P j
    · obtain ⟨j,lt,h⟩:=smaller
      exact ih j lt h
    · refine ⟨bound,at_bound,?_⟩
      intro j h
      exact Nat.le_of_not_gt (fun lt=>smaller ⟨j,lt,h⟩)

private def sum : List A→A
  | []=>0
  | x::xs=>x+sum xs

private theorem perm_sum {xs ys:List A} (h:xs.Perm ys):sum xs=sum ys := by
  induction h with
  | nil=>rfl
  | cons x _ ih=>exact congrArg (x+·) ih
  | swap x y xs=>simp only [sum];grind
  | trans _ _ ih jh=>exact ih.trans jh

private theorem sum_shift (xs:List A) (z:A):sum (xs.map (fun x=>x+z))=sum xs+mulNat xs.length z := by
  induction xs with
  | nil=>simp only [List.map_nil,sum,List.length_nil,zero];grind
  | cons x xs ih=>simp only [List.map_cons,sum,List.length_cons,succ,ih];grind

theorem order_kills {q:Nat} (N:Numbering A q) (z:A):mulNat q z=0 := by
  let xs:=(List.finRange q).map N.value
  have inj {a b:Fin q} (h:N.value a=N.value b):a=b :=
    (N.left a).symm.trans ((congrArg N.index h).trans (N.left b))
  have nd:xs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h e=>h (inj e)))
  have full (x:A):x∈xs:=List.mem_map.mpr ⟨N.index x,List.mem_finRange _,N.right x⟩
  have shift {a b:A} (h:a+z=b+z):a=b:=by grind
  have sn:(xs.map (fun x=>x+z)).Nodup:=List.pairwise_map.mpr (nd.imp (fun h e=>h (shift e)))
  have perm:=(List.perm_ext_iff_of_nodup sn nd).mpr (fun x=>Iff.intro (fun _=>full _) (fun _=>
    List.mem_map.mpr ⟨x-z,full _,by grind⟩))
  have eq:sum xs=sum xs+mulNat xs.length z:=(perm_sum perm).symm.trans (sum_shift xs z)
  have len:xs.length=q:=by simp [xs]
  rw [len] at eq
  grind

def Prime (p:Nat):Prop := 2≤p ∧ ∀ d,d∣p→d=1∨d=p

def MixedScalar (A:Type u) [IntModule A] (n:Nat):Prop :=
  (∃ x:A,mulNat n x≠0) ∧ ∃ y:A,∀ x:A,mulNat n x≠y

/-- If no scalar endomorphism has a nonzero proper image, then a prime
annihilates every group element. -/
theorem prime_exponent {q:Nat} (N:Numbering A q) (two:2≤q)
    (no:∀ n,¬MixedScalar A n) : ∃ p,Prime p ∧ ∀ x:A,mulNat p x=0 := by
  have some_ne:∃ x:A,x≠0 := by
    let i:Fin q:=⟨0,by omega⟩
    let j:Fin q:=⟨1,by omega⟩
    apply Classical.byContradiction
    intro absent
    have none (x:A):x=0:=Classical.byContradiction (fun h=>absent ⟨x,h⟩)
    have eq:N.value i=N.value j:=(none _).trans (none _).symm
    have same: i=j := (N.left i).symm.trans ((congrArg N.index eq).trans (N.left j))
    exact (by decide : (0:Nat)≠1) (congrArg Fin.val same)
  obtain ⟨p,⟨pos,all⟩,minimal⟩:=least (P:=fun m=>0<m∧∀ x:A,mulNat m x=0)
    (bound:=q) ⟨by omega,order_kills N⟩
  have p2:2≤p := by
    apply Classical.byContradiction
    intro small
    have val:p=1:=by omega
    obtain ⟨x,nz⟩:=some_ne
    exact nz ((one x).symm.trans (val ▸ all x))
  refine ⟨p,⟨p2,?_⟩,all⟩
  intro d hd
  obtain ⟨e,prod⟩:=hd
  by_cases h1:d=1
  · exact Or.inl h1
  right
  apply Classical.byContradiction
  intro ne
  have dpos:0<d := by by_cases h:d=0; subst d;simp at prod;omega;omega
  have epos:0<e := by by_cases h:e=0; subst e;simp at prod;omega;omega
  have less:d<p:=by have:=Nat.le_of_dvd (by omega : 0<p) (show d∣p from ⟨e,prod⟩);omega
  have small:e<p:=by have:=Nat.mul_le_mul_right e (show 2≤d by omega);rw [←prod] at this;omega
  have active:∃ x:A,mulNat d x≠0 := by
    apply Classical.byContradiction
    intro absent
    have bad (x:A):mulNat d x=0:=Classical.byContradiction (fun h=>absent ⟨x,h⟩)
    have:=minimal d ⟨dpos,bad⟩;omega
  have onto (y:A):∃ x:A,mulNat d x=y := by
    apply Classical.byContradiction
    intro miss
    exact no d ⟨active,y,fun x h=>miss ⟨x,h⟩⟩
  have kills (y:A):mulNat e y=0 := by
    obtain ⟨x,rfl⟩:=onto y
    rw [←times,Nat.mul_comm,←prod]
    exact all x
  have:=minimal e ⟨epos,kills⟩
  omega

#print axioms order_kills
#print axioms prime_exponent
end Ramsey552.GroupScalar
