import PrincipalColors

/-! The image and quotient of a finite additive group endomorphism give
complementary finite colors indexed by the group order. -/
namespace Ramsey552.FiniteGroupImages
open Lean.Grind PrincipalColors

private def unique [DecidableEq A] : List A→List A
  | [] => []
  | x::xs => if x∈xs then unique xs else x::unique xs

private theorem mem_unique [DecidableEq A] (x:A) (xs:List A) : x∈unique xs ↔ x∈xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    unfold unique
    split <;> rename_i h
    · rw [ih,List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl|old) <;> assumption
    · simp only [List.mem_cons,ih]

private theorem unique_nodup [DecidableEq A] (xs:List A) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    unfold unique
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun v=>h ((mem_unique _ _).mp v),ih⟩

private def product (as:List A) (bs:List B) : List (A×B) := as.flatMap (fun a=>bs.map (a,·))

private theorem mem_product {as:List A} {bs:List B} {p:A×B} : p∈product as bs ↔ p.1∈as ∧ p.2∈bs := by
  obtain ⟨a,b⟩:=p
  constructor
  · intro h
    obtain ⟨i,hi,found⟩:=List.mem_flatMap.mp h
    obtain ⟨j,hj,eq⟩:=List.mem_map.mp found
    cases eq
    exact ⟨hi,hj⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

private theorem product_nodup {as:List A} {bs:List B} (ad:as.Nodup) (bd:bs.Nodup) :
    (product as bs).Nodup := by
  induction as with
  | nil => simp [product]
  | cons i xs ih =>
    have h:=List.nodup_cons.mp ad
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (bd.imp (fun ne eq=>ne (congrArg Prod.snd eq))),ih h.2,?_⟩
    intro p hp t ht eq
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hp
    exact h.1 (by simpa only [←eq] using (mem_product.mp ht).1)

private theorem product_length (as:List A) (bs:List B) : (product as bs).length=as.length*bs.length := by
  induction as with
  | nil => simp [product]
  | cons a as ih =>
    change (bs.map (a,·) ++ product as bs).length=(as.length+1)*bs.length
    simp only [List.length_append,List.length_map,ih,Nat.succ_mul,Nat.add_comm]

private theorem two_le {xs:List A} {x y:A} (hx:x∈xs) (hy:y∈xs) (ne:x≠y) : 2≤xs.length := by
  have n:([x,y]:List A).Nodup := by simp [ne]
  apply n.length_le_of_subset
  intro a h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> assumption

private noncomputable def lookup (xs:List A) (x:A) (h:x∈xs) : Fin xs.length :=
  Classical.choose (List.mem_iff_get.mp h)

private theorem get_lookup (xs:List A) (x:A) (h:x∈xs) : xs.get (lookup xs x h)=x :=
  Classical.choose_spec (List.mem_iff_get.mp h)

variable {R:Type u} [IntModule R]

structure Morphism (R:Type u) [IntModule R] where
  fn:R→R
  zero:fn 0=0
  add:∀ x y,fn (x+y)=fn x+fn y

private theorem neg (M:Morphism R) (x:R):M.fn (-x)= - M.fn x := by
  have h:=M.add (-x) x
  rw [show -x+x=0 from by grind,M.zero] at h
  grind

private def congruence (M:Morphism R) : Setoid R where
  r x y := ∃ w:R,y=x+M.fn w
  iseqv := ⟨fun x=>⟨0,by rw [M.zero];grind⟩,
    fun {x y} ⟨w,h⟩=>⟨-w,by rw [neg];grind⟩,
    fun {x y z} ⟨w,h⟩ ⟨v,k⟩=>⟨w+v,by rw [M.add];grind⟩⟩

/-- Fiber colors of a nonzero, nonsurjective additive endomorphism. -/
theorem factors {q:Nat} (N:Numbering R q) (M:Morphism R)
    (nz:∃ x,M.fn x≠0) (missing:∃ y,∀ x,M.fn x≠y) :
    ∃ (r s:Nat) (row:R→Fin r) (col:R→Fin s), r*s=q ∧ 2≤r ∧ 2≤s ∧
      (∀ x y,row x=row y→∃ w:R,y=x+M.fn w) ∧
      ∀ x y,col x=col y→M.fn x=M.fn y := by
  classical
  let xs:=(List.finRange q).map N.value
  have iv {x y:Fin q} (e:N.value x=N.value y) : x=y :=
    (N.left x).symm.trans ((congrArg N.index e).trans (N.left y))
  have xnd: xs.Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq=>ne (iv eq)))
  have xall (x:R):x∈xs := List.mem_map.mpr ⟨N.index x,List.mem_finRange _,N.right x⟩
  let S:=congruence M
  let mk:=Quotient.mk S
  let bases:=unique (xs.map mk)
  have allbase (c:Quotient S):c∈bases := by
    obtain ⟨x,h⟩:=Quotient.exists_rep c
    exact (mem_unique _ _).mpr (List.mem_map.mpr ⟨x,xall x,h⟩)
  let I (x:R) := ∃ w:R,x=M.fn w
  let ideal:=xs.filter (fun x=>decide (I x))
  have membership (x:R):x∈ideal ↔ I x := by
    change x∈xs.filter (fun z=>decide (I z)) ↔ I x
    simp [xall]
  let rep (c:Quotient S):=Classical.choose (Quotient.exists_rep c)
  have back (c:Quotient S):mk (rep c)=c := Classical.choose_spec (Quotient.exists_rep c)
  let F (p:Quotient S × R):=rep p.1+p.2
  let pairs:=product bases ideal
  have projection (p:Quotient S × R) (hp:p∈pairs) : mk (F p)=p.1 := by
    obtain ⟨w,hw⟩:=(membership _).mp (mem_product.mp hp).2
    apply Eq.trans _ (back _)
    apply Eq.symm
    apply Quotient.sound
    exact ⟨w,congrArg (rep p.1+·) hw⟩
  have finj {p t:Quotient S × R} (hp:p∈pairs) (ht:t∈pairs) (eq:F p=F t) : p=t := by
    have c:p.1=t.1 := (projection p hp).symm.trans ((congrArg mk eq).trans (projection t ht))
    apply Prod.ext c
    change rep p.1+p.2=rep t.1+t.2 at eq
    rw [c] at eq
    grind
  have pairsnd:pairs.Nodup := product_nodup (unique_nodup (xs.map mk)) (xnd.filter _)
  have nodup:(pairs.map F).Nodup := List.pairwise_map.mpr (pairsnd.imp_of_mem (fun hp ht ne eq=>ne (finj hp ht eq)))
  have cover (x:R) : x∈pairs.map F := by
    let c:=mk x
    obtain ⟨w,hw⟩ : ∃ w:R,x=rep c+M.fn w := Quotient.exact (back c)
    have wi:M.fn w∈ideal := (membership _).mpr ⟨w,rfl⟩
    exact List.mem_map.mpr ⟨(c,M.fn w),mem_product.mpr ⟨allbase c,wi⟩,hw.symm⟩
  have perm : (pairs.map F).Perm xs := (List.perm_ext_iff_of_nodup nodup xnd).mpr
    (fun x=>⟨fun _=>xall x,fun _=>cover x⟩)
  have size : bases.length*ideal.length=q := by
    have h:=perm.length_eq
    simpa only [List.length_map,pairs,product_length,xs,List.length_finRange] using h
  obtain ⟨outside,not_hit⟩:=missing
  obtain ⟨b,nonzero⟩:=nz
  have nbase:mk 0≠mk outside := by
    intro e
    obtain ⟨w,h⟩:=Quotient.exact e
    change outside=0+M.fn w at h
    exact not_hit w (by grind)
  have zeroI:(0:R)∈ideal := (membership _).mpr ⟨0,M.zero.symm⟩
  have bI:M.fn b∈ideal := (membership _).mpr ⟨b,rfl⟩
  have inI (u:R) : M.fn u∈ideal := (membership _).mpr ⟨u,rfl⟩
  let row (x:R):=lookup bases (mk x) (allbase _)
  let col (x:R):=lookup ideal (M.fn x) (inI _)
  refine ⟨_,_,row,col,size,two_le (allbase _) (allbase _) nbase,two_le bI zeroI nonzero,?_,?_⟩
  · intro x y hr
    have re:mk x=mk y := (get_lookup _ _ _).symm.trans ((congrArg bases.get hr).trans (get_lookup _ _ _))
    exact Quotient.exact re
  · intro x y hc
    exact (get_lookup _ _ _).symm.trans ((congrArg ideal.get hc).trans (get_lookup _ _ _))

#print axioms factors
end Ramsey552.FiniteGroupImages
