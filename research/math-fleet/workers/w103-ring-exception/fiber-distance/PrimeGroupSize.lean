import GroupScalar

/-! A finite additive group annihilated by a prime has prime-power order.
The proof counts the translates when enlarging a subgroup by one generator. -/
namespace Ramsey552.PrimeGroupSize
open Lean.Grind PrincipalColors GroupScalar

variable {A:Type u} [IntModule A]

structure SubgroupList (A:Type u) [IntModule A] (p:Nat) where
  xs:List A
  distinct:xs.Nodup
  zero:(0:A)∈xs
  sub:∀ x,x∈xs→∀ y,y∈xs→x-y∈xs
  power:∃ d,xs.length=p^d

private theorem plus (S:SubgroupList A p) {x y:A} (a:x∈S.xs) (b:y∈S.xs):x+y∈S.xs := by
  have neg:=S.sub 0 S.zero y b
  have h:=S.sub x a (0-y) neg
  rwa [show x-(0-y)=x+y from by grind] at h

private theorem multiples (S:SubgroupList A p) {a:A} (h:a∈S.xs) (d:Nat):mulNat d a∈S.xs := by
  induction d with
  | zero=>rw [zero];exact S.zero
  | succ i ih=>rw [succ];exact plus S ih h

private theorem reduce {p:Nat} {x:A} (kill:mulNat p x=0) (m:Nat) : mulNat (m%p) x=mulNat m x := by
  have eq:m%p+(m/p)*p=m := by rw [Nat.mul_comm (m/p) p];exact Nat.mod_add_div m p
  calc
    mulNat (m%p) x=mulNat (m%p) x+mulNat (m/p) (mulNat p x) := by rw [kill,on_zero];grind
    _=mulNat (m%p+(m/p)*p) x := by rw [add,times]
    _=mulNat m x := congrArg (fun k=>mulNat k x) eq

private theorem first_return (S:SubgroupList A p) (hp:Prime p) (x:A) (outside:x∉S.xs) (kill:mulNat p x=0)
    {i:Nat} (pos:0<i) (small:i<p) : mulNat i x∉S.xs := by
  intro bad
  obtain ⟨d,⟨positive,hit⟩,minimal⟩:=least (P:=fun n=>0<n∧mulNat n x∈S.xs) (bound:=p)
    ⟨by have:=hp.1;omega,kill ▸ S.zero⟩
  have all_hit:=multiples S hit (p/d)
  have eq:p%d+(p/d)*d=p := by rw [Nat.mul_comm (p/d) d];exact Nat.mod_add_div p d
  have val:mulNat (p%d) x+mulNat (p/d) (mulNat d x)=0 := by rw [←times,←add,eq,kill]
  have remainder:mulNat (p%d) x∈S.xs := by
    have neg:=S.sub 0 S.zero _ all_hit
    rwa [show 0-mulNat (p/d) (mulNat d x)=mulNat (p%d) x from by grind] at neg
  have divides:d∣p := by
    apply Nat.dvd_of_mod_eq_zero
    have lt:=Nat.mod_lt p positive
    by_cases z:p%d=0
    · exact z
    · have:=minimal (p%d) ⟨by omega,remainder⟩
      omega
  rcases hp.2 d divides with one|whole
  · subst d
    exact outside ((GroupScalar.one x) ▸ hit)
  · have:=minimal i ⟨pos,bad⟩
    omega

private def extend (xs:List A) (x:A) (p:Nat):List A :=
  (List.finRange p).flatMap (fun i=>xs.map (fun a=>a+mulNat i.val x))

private theorem member {xs:List A} {x z:A}: z∈extend xs x p ↔ ∃ i:Fin p,∃ a∈xs,a+mulNat i.val x=z := by
  constructor
  · intro h
    obtain ⟨i,_,found⟩:=List.mem_flatMap.mp h
    obtain ⟨a,ha,e⟩:=List.mem_map.mp found
    exact ⟨i,a,ha,e⟩
  · rintro ⟨i,a,ha,e⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨a,ha,e⟩⟩

private theorem size (xs:List A) (x:A) (p:Nat): (extend xs x p).length=p*xs.length := by
  have count (is:List (Fin p)):(is.flatMap (fun i=>xs.map (fun a=>a+mulNat i.val x))).length=is.length*xs.length := by
    induction is with
    | nil=>simp
    | cons i is ih=>simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul];omega
  simpa only [extend,List.length_finRange] using count (List.finRange p)

private theorem separate (S:SubgroupList A p) (hp:Prime p) (x:A) (outside:x∉S.xs) (kill:mulNat p x=0)
    {i j:Fin p} (lt:i.val<j.val) {a b:A} (ha:a∈S.xs) (hb:b∈S.xs) :
    a+mulNat i.val x≠b+mulNat j.val x := by
  intro eq
  have facts:=S.sub a ha b hb
  have eqj:i.val+(j.val-i.val)=j.val:=by omega
  rw [←eqj,add] at eq
  have diff:a-b=mulNat (j.val-i.val) x:=by grind
  exact first_return S hp x outside kill (by omega) (by have:=j.isLt;omega) (diff ▸ facts)

private theorem distinct (S:SubgroupList A p) (hp:Prime p) (x:A) (outside:x∉S.xs) (kill:mulNat p x=0) :
    (extend S.xs x p).Nodup := by
  have go (is:List (Fin p)) (nd:is.Nodup) :
      (is.flatMap (fun i=>S.xs.map (fun a=>a+mulNat i.val x))).Nodup := by
    induction is with
    | nil=>simp
    | cons i is ih=>
      have h:=List.nodup_cons.mp nd
      refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (S.distinct.imp (fun ne eq=>ne (by grind))),ih h.2,?_⟩
      intro a ha b hb eq
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
      obtain ⟨j,hj,hb⟩:=List.mem_flatMap.mp hb
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hb
      have ne:i.val≠j.val:=fun e=>h.1 (Fin.ext e ▸ hj)
      by_cases lt:i.val<j.val
      · exact separate S hp x outside kill lt hu hv eq
      · exact separate S hp x outside kill (by omega : j.val<i.val) hv hu eq.symm
  exact go _ (List.nodup_finRange _)

private theorem expand (S:SubgroupList A p) (hp:Prime p) (x:A) (outside:x∉S.xs) (kill:mulNat p x=0) :
    ∃ T:SubgroupList A p,x∈T.xs ∧ ∀ a,a∈S.xs→a∈T.xs := by
  have positive:=hp.1
  have embed (a:A) (h:a∈S.xs):a∈extend S.xs x p :=
    member.mpr ⟨⟨0,by omega⟩,a,h,by rw [zero];grind⟩
  refine ⟨⟨extend S.xs x p,distinct S hp x outside kill,embed 0 S.zero,?_,?_⟩,?_,embed⟩
  · intro a ha b hb
    obtain ⟨i,u,hu,rfl⟩:=member.mp ha
    obtain ⟨j,v,hv,rfl⟩:=member.mp hb
    let m:=i.val+p-j.val
    have eq:m+j.val=i.val+p:=by dsimp [m];have:=j.isLt;omega
    have scalar:mulNat m x+mulNat j.val x=mulNat i.val x:=by
      rw [←add,eq,add,kill];grind
    refine member.mpr ⟨⟨m%p,Nat.mod_lt _ (by omega)⟩,u-v,S.sub _ hu _ hv,?_⟩
    change u-v+mulNat (m%p) x=(u+mulNat i.val x)-(v+mulNat j.val x)
    rw [reduce kill];grind
  · obtain ⟨d,e⟩:=S.power
    exact ⟨d+1,by rw [size,e,Nat.pow_succ,Nat.mul_comm]⟩
  · exact member.mpr ⟨⟨1,by omega⟩,0,S.zero,by rw [one];grind⟩

/-- A finite group of prime exponent has prime-power cardinality. -/
theorem power {q p:Nat} (N:Numbering A q) (hp:Prime p) (kills:∀ x:A,mulNat p x=0) :
    ∃ d,q=p^d := by
  have pass (ls:List A) (S:SubgroupList A p):∃ T:SubgroupList A p,
      (∀ a,a∈ls→a∈T.xs) ∧ ∀ a,a∈S.xs→a∈T.xs := by
    induction ls generalizing S with
    | nil=>exact ⟨S,by simp,fun _ h=>h⟩
    | cons x ls ih=>
      have extension:∃ U:SubgroupList A p,x∈U.xs ∧ ∀ a,a∈S.xs→a∈U.xs := by
        by_cases known:x∈S.xs
        · exact ⟨S,known,fun _ h=>h⟩
        · exact expand S hp x known (kills x)
      obtain ⟨U,hx,contains⟩:=extension
      obtain ⟨T,rest,uu⟩:=ih U
      exact ⟨T,fun a h=>((List.mem_cons.mp h).elim (fun eq=>eq ▸ uu x hx) (rest a)),fun a h=>uu _ (contains a h)⟩
  let base:SubgroupList A p:=⟨[0],by simp,by simp,by intro x hx y hy;simp at hx hy;subst_vars;simp [show (0:A)-0=0 from by grind],0,by simp⟩
  let xs:=(List.finRange q).map N.value
  have full (x:A):x∈xs:=List.mem_map.mpr ⟨N.index x,List.mem_finRange _,N.right x⟩
  have inj {i j:Fin q} (e:N.value i=N.value j):i=j:=(N.left i).symm.trans ((congrArg N.index e).trans (N.left j))
  have nd:xs.Nodup:=List.pairwise_map.mpr ((List.nodup_finRange q).imp (fun ne e=>ne (inj e)))
  obtain ⟨T,cover,_⟩:=pass xs base
  have perm:=(List.perm_ext_iff_of_nodup nd T.distinct).mpr (fun x=>⟨cover x,fun _=>full x⟩)
  obtain ⟨d,hd⟩:=T.power
  exact ⟨d,by simpa only [xs,List.length_map,List.length_finRange] using perm.length_eq.trans hd⟩

/-- A group of non-prime-power order has a nonzero proper scalar image. -/
theorem mixed {q:Nat} (N:Numbering A q) (two:2≤q)
    (nonpower:∀ p,Prime p→∀ d,q≠p^d) : ∃ m,MixedScalar A m := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,hp,kills⟩:=prime_exponent N two (fun n h=>no ⟨n,h⟩)
  obtain ⟨d,e⟩:=power N hp kills
  exact nonpower p hp d e

#print axioms power
#print axioms mixed
end Ramsey552.PrimeGroupSize
