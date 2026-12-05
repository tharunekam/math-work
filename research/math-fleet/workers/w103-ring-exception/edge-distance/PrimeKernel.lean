import PrimeImage

/-! A second distinct prime divisor uniformly bounds the number of
p-torsion row tags, using the disjoint translates by another prime subgroup. -/
namespace Ramsey552.PrimeKernel
open Lean.Grind PrincipalColors GroupScalar PrimeTorsion

theorem cross_period {A:Type u} [IntModule A] (N:Numbering A q)
    (hp:Prime p) (hq:Prime v) (different:p≠v) {z:A} (period:Exact z v):
    Exact (mulNat p z) v:=by
  have killed:mulNat v (mulNat p z)=0:=by rw [←times,Nat.mul_comm,times,period.2.1,on_zero]
  have nz:mulNat p z≠0:=by
    intro eq
    rcases hp.2 v (period_divides period eq) with one|same
    · have:=hq.1;omega
    · exact different same.symm
  obtain ⟨b,actual⟩:=exact_period N (mulNat p z)
  rcases hq.2 b (period_divides actual killed) with one|same
  · have bad:=actual.2.1;rw [one,GroupScalar.one] at bad;exact False.elim (nz bad)
  · exact same ▸ actual

theorem colors {A:Type u} [IntModule A] {q p v:Nat} (N:Numbering A q) (hp:Prime p) (hv:Prime v)
    (different:p≠v) (vd:v∣q) (f:Fin t→A) (killed:∀ i,mulNat p (f i)=0):
    ∃(r:Nat)(tag:Fin t→Fin r),v*r≤q ∧ ∀i j,tag i=tag j→f i=f j:=by
  classical
  let xs:=(List.finRange q).map N.value
  have all (x:A):x∈xs:=List.mem_map.mpr ⟨N.index x,List.mem_finRange _,N.right x⟩
  have inj {i j:Fin q} (e:N.value i=N.value j):i=j:=(N.left i).symm.trans ((congrArg N.index e).trans (N.left j))
  have nd:xs.Nodup:=List.pairwise_map.mpr ((List.nodup_finRange q).imp (fun h e=>h (inj e)))
  let K:=xs.filter (fun y=>decide (mulNat p y=0))
  have mem (y:A):y∈K↔mulNat p y=0:=by simp [K,all]
  have nK:K.Nodup:=nd.filter _
  obtain ⟨z,hz⟩:=cauchy N hv vd
  have other:=cross_period N hp hv different hz
  let tag (i:Fin v) (a:A):=a+mulNat i.val z
  have retrieve {i:Fin v} {a:A} (ha:a∈K):mulNat p (tag i a)=mulNat i.val (mulNat p z):=by
    change mulNat p (a+mulNat i.val z)=_
    rw [distribute,(mem _).mp ha,←times,Nat.mul_comm p i.val,times]
    grind
  have sep {i j:Fin v} {a b:A} (ha:a∈K) (hb:b∈K) (e:tag i a=tag j b):a=b ∧ i=j:=by
    have eq:mulNat i.val (mulNat p z)=mulNat j.val (mulNat p z):=
      (retrieve ha).symm.trans ((congrArg (mulNat p) e).trans (retrieve hb))
    have ij:=PrimeImage.distinct_multiples other eq
    subst j
    change a+mulNat i.val z=b+mulNat i.val z at e
    exact ⟨by grind,rfl⟩
  have distinct (is:List (Fin v)) (h:is.Nodup):(is.flatMap (fun i=>K.map (tag i))).Nodup:=by
    induction is with
    | nil=>simp
    | cons i is ih=>
      have hi:=List.nodup_cons.mp h
      refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr
        (nK.imp_of_mem (fun ha hb ne e=>ne (sep ha hb e).1)),ih hi.2,?_⟩
      intro a ha b hb e
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
      obtain ⟨j,hj,hb⟩:=List.mem_flatMap.mp hb
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hb
      exact hi.1 ((sep hu hw e).2 ▸ hj)
  have count (is:List (Fin v)):(is.flatMap (fun i=>K.map (tag i))).length=is.length*K.length:=by
    induction is with
    | nil=>simp
    | cons i is ih=>simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul];omega
  have size:=(distinct _ (List.nodup_finRange v)).length_le_of_subset (l₂:=xs) (fun {_} _=>all _)
  rw [count,List.length_finRange] at size
  have get (i:Fin t):∃ j:Fin K.length,K.get j=f i:=List.mem_iff_get.mp ((mem _).mpr (killed i))
  let code (i:Fin t):=Classical.choose (get i)
  have value (i:Fin t):K.get (code i)=f i:=Classical.choose_spec (get i)
  exact ⟨_,code,by simpa only [xs,List.length_map,List.length_finRange] using size,
    fun i j eq=>(value i).symm.trans ((congrArg K.get eq).trans (value j))⟩

#print axioms cross_period
#print axioms colors
end Ramsey552.PrimeKernel
