import FamilyUnion

/-! Enumeration of directed template incidences by a class and a fiber coordinate. -/
namespace Ramsey552.EdgeGrid

def cells (xs:List A) (ys:List B):List (A×B):=xs.flatMap (fun x=>ys.map (x,·))

theorem membership {p:A×B} {xs:List A} {ys:List B}:p∈cells xs ys ↔ p.1∈xs∧p.2∈ys:=by
  obtain ⟨a,b⟩:=p
  constructor
  · intro h
    obtain ⟨i,hi,found⟩:=List.mem_flatMap.mp h
    obtain ⟨j,hj,eq⟩:=List.mem_map.mp found
    cases eq
    exact ⟨hi,hj⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem distinct {xs:List A} {ys:List B} (xnd:xs.Nodup) (ynd:ys.Nodup):(cells xs ys).Nodup:=by
  induction xs with
  | nil=>simp [cells]
  | cons x xs ih=>
    have h:=List.nodup_cons.mp xnd
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (ynd.imp (fun no eq=>no (congrArg Prod.snd eq))),ih h.2,?_⟩
    intro p hp t ht eq
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hp
    exact h.1 (by simpa only [←eq] using (membership.mp ht).1)

theorem size (xs:List A) (ys:List B):(cells xs ys).length=xs.length*ys.length:=by
  induction xs with
  | nil=>simp [cells]
  | cons x xs ih=>
    change (ys.map (x,·)++cells xs ys).length=(xs.length+1)*ys.length
    simp only [List.length_append,List.length_map,ih,Nat.succ_mul];omega

theorem row_count (xs:List A) (ys:List B) (f:A→Bool):
    (cells xs ys).countP (fun z=>f z.1)=xs.countP f*ys.length:=by
  have block (x:A):(ys.map (x,·)).countP (fun z=>f z.1)=(if f x then ys.length else 0):=by
    induction ys with
    | nil=>simp
    | cons b bs ih=>cases a:f x <;> simp [a] at ih ⊢ <;> omega
  induction xs with
  | nil=>simp [cells]
  | cons x xs ih=>
    change ((ys.map (x,·))++cells xs ys).countP (fun z=>f z.1)=_
    rw [List.countP_append,block,ih]
    cases h:f x <;> simp [h,Nat.succ_mul] <;> omega

#print axioms row_count
end Ramsey552.EdgeGrid
