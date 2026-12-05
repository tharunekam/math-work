import GroupScalar

/-! Cauchy's theorem for a finitely enumerated abelian group. -/
namespace Ramsey552.PrimeTorsion
open Lean.Grind GroupScalar PrincipalColors

variable {A:Type u} [IntModule A]

structure Closed (A:Type u) [IntModule A] where
  xs:List A
  distinct:xs.Nodup
  zero:(0:A)∈xs
  sub:∀ x,x∈xs→∀ y,y∈xs→x-y∈xs

private theorem plus (S:Closed A) {x y:A} (a:x∈S.xs) (b:y∈S.xs):x+y∈S.xs:=by
  have neg:=S.sub 0 S.zero y b
  have h:=S.sub x a (0-y) neg
  rwa [show x-(0-y)=x+y from by grind] at h

private theorem multiples (S:Closed A) {a:A} (h:a∈S.xs) (d:Nat):mulNat d a∈S.xs:=by
  induction d with
  | zero=>rw [zero];exact S.zero
  | succ i ih=>rw [succ];exact plus S ih h

def Period (S:Closed A) (x:A) (m:Nat):Prop:=0<m ∧ mulNat m x∈S.xs ∧ ∀ i,0<i→mulNat i x∈S.xs→m≤i

private theorem period (N:Numbering A q) (S:Closed A) (x:A):∃ m,Period S x m := by
  have pos:= (N.index 0).isLt
  obtain ⟨m,⟨mp,mem⟩,first⟩:=least (P:=fun n=>0<n∧mulNat n x∈S.xs) (bound:=q)
    ⟨by omega,order_kills N x ▸ S.zero⟩
  exact ⟨m,mp,mem,fun a h ha=>first a ⟨h,ha⟩⟩

private theorem divides (S:Closed A) {x:A} {m n:Nat} (h:Period S x m) (hn:mulNat n x∈S.xs):m∣n := by
  obtain ⟨mp,hit,first⟩:=h
  have repeated:=multiples S hit (n/m)
  have eq:n%m+(n/m)*m=n:=by rw [Nat.mul_comm (n/m) m];exact Nat.mod_add_div n m
  have val:mulNat (n%m) x+mulNat (n/m) (mulNat m x)=mulNat n x:=by rw [←times,←add,eq]
  have rem:mulNat (n%m) x∈S.xs:=by
    have sub:=S.sub _ hn _ repeated
    rwa [show mulNat n x-mulNat (n/m) (mulNat m x)=mulNat (n%m) x from by grind] at sub
  apply Nat.dvd_of_mod_eq_zero
  have less:=Nat.mod_lt n mp
  by_cases z:n%m=0
  · exact z
  · have:=first _ (by omega) rem;omega

def trivial (A:Type u) [IntModule A]:Closed A :=
  ⟨[0],by simp,by simp,by intro x hx y hy;simp at hx hy;subst_vars;simp [show (0:A)-0=0 from by grind]⟩

def Exact (x:A) (m:Nat):Prop:=0<m ∧ mulNat m x=0 ∧ ∀ i,0<i→mulNat i x=0→m≤i

theorem exact_period (N:Numbering A q) (x:A):∃ m,Exact x m:=by
  obtain ⟨m,h⟩:=period N (trivial A) x
  simpa [Period,Exact,trivial] using (show ∃ m,Period (trivial A) x m from ⟨m,h⟩)

theorem period_divides {x:A} (h:Exact x m) (v:mulNat n x=0):m∣n := by
  apply divides (trivial A) (x:=x)
  · simpa [Period,Exact,trivial] using h
  · simpa [trivial] using v

private def union (S:Closed A) (x:A) (m:Nat):List A:=
  (List.finRange m).flatMap (fun i=>S.xs.map (fun a=>a+mulNat i.val x))

private theorem mem_union {S:Closed A} {x z:A}:
    z∈union S x m↔∃ i:Fin m,∃ a∈S.xs,a+mulNat i.val x=z:=by
  constructor
  · intro h
    obtain ⟨i,_,found⟩:=List.mem_flatMap.mp h
    obtain ⟨a,ha,e⟩:=List.mem_map.mp found
    exact ⟨i,a,ha,e⟩
  · rintro ⟨i,a,ha,e⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨a,ha,e⟩⟩

private theorem size (S:Closed A) (x:A) (m:Nat):(union S x m).length=m*S.xs.length:=by
  have count (is:List (Fin m)):(is.flatMap (fun i=>S.xs.map (fun a=>a+mulNat i.val x))).length=is.length*S.xs.length:=by
    induction is with
    | nil=>simp
    | cons i is ih=>simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul];omega
  simpa only [union,List.length_finRange] using count (List.finRange m)

private theorem separate (S:Closed A) (x:A) (h:Period S x m) {i j:Fin m} (lt:i.val<j.val) {a b:A}
    (ha:a∈S.xs) (hb:b∈S.xs):a+mulNat i.val x≠b+mulNat j.val x:=by
  intro eq
  have inside:=S.sub a ha b hb
  have sum:i.val+(j.val-i.val)=j.val:=by omega
  rw [←sum,add] at eq
  have diff:a-b=mulNat (j.val-i.val) x:=by grind
  have bound:=h.2.2 (j.val-i.val) (by omega) (diff ▸ inside)
  have:=j.isLt;omega

private theorem distinct (S:Closed A) (x:A) (h:Period S x m):(union S x m).Nodup:=by
  have go (is:List (Fin m)) (nd:is.Nodup) :
      (is.flatMap (fun i=>S.xs.map (fun a=>a+mulNat i.val x))).Nodup:=by
    induction is with
    | nil=>simp
    | cons i is ih=>
      have both:=List.nodup_cons.mp nd
      refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr (S.distinct.imp (fun ne eq=>ne (by grind))),ih both.2,?_⟩
      intro a ha b hb eq
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ha
      obtain ⟨j,hj,hb⟩:=List.mem_flatMap.mp hb
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hb
      have ne:i.val≠j.val:=fun e=>both.1 (Fin.ext e ▸ hj)
      by_cases lt:i.val<j.val
      · exact separate S x h lt hu hv eq
      · exact separate S x h (by omega : j.val<i.val) hv hu eq.symm
  exact go _ (List.nodup_finRange _)

private theorem expand (S:Closed A) (x:A) (h:Period S x m) (outside:x∉S.xs):
    ∃ T:Closed A,T.xs.length=m*S.xs.length ∧ x∈T.xs ∧ ∀ a,a∈S.xs→a∈T.xs:=by
  have mp:=h.1
  have two:2≤m:=by
    by_cases one:m=1
    · have hit:=h.2.1;rw [one,GroupScalar.one] at hit;exact False.elim (outside hit)
    · omega
  have embed (a:A) (ha:a∈S.xs):a∈union S x m:=mem_union.mpr ⟨⟨0,by omega⟩,a,ha,by rw [zero];grind⟩
  refine ⟨⟨union S x m,distinct S x h,embed 0 S.zero,?_⟩,size _ _ _,?_,embed⟩
  · intro a ha b hb
    obtain ⟨i,u,hu,rfl⟩:=mem_union.mp ha
    obtain ⟨j,v,hv,rfl⟩:=mem_union.mp hb
    by_cases le:j.val≤i.val
    · have eq:i.val-j.val+j.val=i.val:=by omega
      have eq':mulNat (i.val-j.val) x+mulNat j.val x=mulNat i.val x:=by rw [←add,eq]
      exact mem_union.mpr ⟨⟨i.val-j.val,by have:=i.isLt;omega⟩,u-v,S.sub _ hu _ hv,by grind⟩
    · let n:=i.val+m-j.val
      have lt:n<m:=by dsimp [n];have:=j.isLt;omega
      have eq:n+j.val=i.val+m:=by dsimp [n];have:=j.isLt;omega
      have rel:mulNat n x+mulNat j.val x=mulNat i.val x+mulNat m x:=by rw [←add,eq,add]
      refine mem_union.mpr ⟨⟨n,lt⟩,(u-v)-mulNat m x,S.sub _ (S.sub _ hu _ hv) _ h.2.1,?_⟩
      change u-v-mulNat m x+mulNat n x=_
      grind
  · exact mem_union.mpr ⟨⟨1,by omega⟩,0,S.zero,by rw [one];grind⟩

private theorem dvd_product {p:Nat} (hp:Prime p) {a b:Nat} (d:p∣a*b):p∣a ∨ p∣b:=by
  rcases hp.2 (p.gcd a) (Nat.gcd_dvd_left p a) with one|whole
  · right
    have common:=Nat.dvd_gcd (Nat.dvd_mul_right p b) d
    rwa [Nat.gcd_mul_right,one,Nat.one_mul] at common
  · exact Or.inl (by simpa only [whole] using Nat.gcd_dvd_right p a)

/-- Cauchy's theorem, including the exact additive period of the witness. -/
theorem cauchy {q p:Nat} (N:Numbering A q) (hp:Prime p) (div:p∣q):∃ x:A,Exact x p:=by
  apply Classical.byContradiction
  intro no
  have avoid (x:A) {n:Nat} (hn:Exact x n):¬p∣n:=by
    rintro ⟨d,prod⟩
    have pp:=hp.1
    have pos:=hn.1
    have dp:0<d:=by by_cases dead:d=0;subst d;simp at prod;omega;omega
    let y:=mulNat d x
    have yz:mulNat p y=0:=by change mulNat p (mulNat d x)=0;rw [←times,←prod];exact hn.2.1
    have nz:y≠0:=by
      intro eq
      have low:=hn.2.2 d dp eq
      have high:=Nat.mul_le_mul_right d pp
      omega
    obtain ⟨b,period⟩:=exact_period N y
    rcases hp.2 b (period_divides period yz) with one|whole
    · have bad:=period.2.1;rw [one,GroupScalar.one] at bad;exact nz bad
    · exact no ⟨y,whole ▸ period⟩
  have pass (ls:List A) (S:Closed A) (safe:¬p∣S.xs.length):∃ T:Closed A,
      ¬p∣T.xs.length ∧ (∀a,a∈ls→a∈T.xs) ∧ ∀a,a∈S.xs→a∈T.xs:=by
    induction ls generalizing S with
    | nil=>exact ⟨S,safe,by simp,fun _ h=>h⟩
    | cons x ls ih=>
      have step:∃ U:Closed A,¬p∣U.xs.length ∧ x∈U.xs ∧ ∀a,a∈S.xs→a∈U.xs:=by
        by_cases inside:x∈S.xs
        · exact ⟨S,safe,inside,fun _ h=>h⟩
        · obtain ⟨m,h⟩:=period N S x
          obtain ⟨n,hx⟩:=exact_period N x
          have md:m∣n:=divides S h (hx.2.1 ▸ S.zero)
          obtain ⟨U,card,hxU,inc⟩:=expand S x h inside
          refine ⟨U,?_,hxU,inc⟩
          rw [card];intro bad
          exact (dvd_product hp bad).elim (fun e=>avoid x hx (Nat.dvd_trans e md)) safe
      obtain ⟨U,up,inU,inner⟩:=step
      obtain ⟨T,tp,tail,outer⟩:=ih U up
      exact ⟨T,tp,fun a ha=>(List.mem_cons.mp ha).elim (fun eq=>eq ▸ outer x inU) (tail a),fun a ha=>outer _ (inner _ ha)⟩
  let xs:=(List.finRange q).map N.value
  have full (x:A):x∈xs:=List.mem_map.mpr ⟨N.index x,List.mem_finRange _,N.right x⟩
  have inj {i j:Fin q} (e:N.value i=N.value j):i=j:=(N.left i).symm.trans ((congrArg N.index e).trans (N.left j))
  have nd:xs.Nodup:=List.pairwise_map.mpr ((List.nodup_finRange q).imp (fun h e=>h (inj e)))
  have pp:=hp.1
  have trivial_ok:¬p∣(trivial A).xs.length:=by
    change ¬p∣1
    intro d;have:=Nat.le_of_dvd (by decide : 0<1) d;omega
  obtain ⟨T,dis,cover,_⟩:=pass xs (trivial A) trivial_ok
  have perm:=(List.perm_ext_iff_of_nodup nd T.distinct).mpr (fun x=>⟨cover x,fun _=>full x⟩)
  have sz:q=T.xs.length:=by simpa [xs] using perm.length_eq
  exact dis (sz ▸ div)

#print axioms exact_period
#print axioms period_divides
#print axioms cauchy
end Ramsey552.PrimeTorsion
