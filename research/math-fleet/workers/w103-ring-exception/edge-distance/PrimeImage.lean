import PrimeTorsion
import HalfHom

/-! A cyclic subgroup of order p in the kernel requires p distinct
preimages for every value in the image of an additive endomorphism. -/
namespace Ramsey552.PrimeImage
open Lean.Grind PrincipalColors GroupScalar FiniteGroupImages PrimeTorsion

theorem distinct_multiples {A:Type u} [IntModule A] {p:Nat} {z:A} (period:Exact z p)
    {i j:Fin p} (same:mulNat i.val z=mulNat j.val z): i=j:=by
  have strict {a b:Fin p} (lt:a.val<b.val) (eq:mulNat a.val z=mulNat b.val z):False:=by
    have sum:a.val+(b.val-a.val)=b.val:=by omega
    have identity:=GroupScalar.add a.val (b.val-a.val) z
    rw [sum,←eq] at identity
    have bad:=period.2.2 (b.val-a.val) (by omega) (by grind)
    have:=b.isLt
    omega
  by_cases lt:i.val<j.val
  · exact False.elim (strict lt same)
  · by_cases gt:j.val<i.val
    · exact False.elim (strict gt same.symm)
    · exact Fin.ext (by omega)

theorem colors {A:Type u} [IntModule A] {q p:Nat} (N:Numbering A q) (D:Morphism A)
    {z:A} (period:Exact z p) (killed:D.fn z=0):
    ∃(s:Nat)(col:A→Fin s),p*s≤q ∧ ∀ x y,col x=col y→D.fn x=D.fn y := by
  classical
  let xs:=(List.finRange q).map N.value
  have all (x:A):x∈xs:=List.mem_map.mpr ⟨N.index x,List.mem_finRange _,N.right x⟩
  have inj {i j:Fin q} (e:N.value i=N.value j):i=j:=(N.left i).symm.trans ((congrArg N.index e).trans (N.left j))
  have nd:xs.Nodup:=List.pairwise_map.mpr ((List.nodup_finRange q).imp (fun h e=>h (inj e)))
  let good (y:A):Prop:=∃x,D.fn x=y
  let ys:=xs.filter (fun y=>decide (good y))
  have member (y:A):y∈ys↔good y:=by simp [ys,all]
  let rep (y:A):=if h:good y then Classical.choose h else 0
  have back {y:A} (mem:y∈ys):D.fn (rep y)=y:=by
    have h:good y:=(member _).mp mem
    simp only [rep,dif_pos h]
    exact Classical.choose_spec h
  let tag (i:Fin p) (y:A):=rep y+mulNat i.val z
  have recover (i:Fin p) {y:A} (h:y∈ys):D.fn (tag i y)=y:=by
    change D.fn (rep y+mulNat i.val z)=y
    rw [D.add,back h,HalfHom.respects,killed,on_zero]
    grind
  have separate {i j:Fin p} {a b:A} (ha:a∈ys) (hb:b∈ys) (e:tag i a=tag j b):a=b ∧ i=j:=by
    have ab:a=b:=(recover i ha).symm.trans ((congrArg D.fn e).trans (recover j hb))
    subst b
    refine ⟨rfl,distinct_multiples period ?_⟩
    change rep a+mulNat i.val z=rep a+mulNat j.val z at e
    grind
  have ndy:ys.Nodup:=nd.filter _
  have distinct (is:List (Fin p)) (h:is.Nodup):(is.flatMap (fun i=>ys.map (tag i))).Nodup:=by
    induction is with
    | nil=>simp
    | cons i is ih=>
      have hi:=List.nodup_cons.mp h
      refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr
        (ndy.imp_of_mem (fun ha hb ne e=>ne (separate ha hb e).1)),ih hi.2,?_⟩
      intro a ha b hb e
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
      obtain ⟨j,hj,hb⟩:=List.mem_flatMap.mp hb
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hb
      exact hi.1 ((separate hu hv e).2 ▸ hj)
  have count (is:List (Fin p)):(is.flatMap (fun i=>ys.map (tag i))).length=is.length*ys.length:=by
    induction is with
    | nil=>simp
    | cons i is ih=>simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul];omega
  have size:=(distinct _ (List.nodup_finRange p)).length_le_of_subset (l₂:=xs) (fun {_} _=>all _)
  rw [count,List.length_finRange] at size
  have get (x:A):∃ i:Fin ys.length,ys.get i=D.fn x:=List.mem_iff_get.mp ((member _).mpr ⟨x,rfl⟩)
  let col (x:A):Fin ys.length:=Classical.choose (get x)
  have value (x:A):ys.get (col x)=D.fn x:=Classical.choose_spec (get x)
  refine ⟨_,col,?_,fun x y eq=>(value x).symm.trans ((congrArg ys.get eq).trans (value y))⟩
  simpa only [xs,List.length_map,List.length_finRange] using size

#print axioms distinct_multiples
#print axioms colors
end Ramsey552.PrimeImage
