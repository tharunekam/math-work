import PrincipalColors
import BoundaryClasses

/-! Explicit finite labels and class degrees for the two-layer construction. -/
namespace Ramsey552.ProductIndex
open PrincipalColors BoundaryClasses

variable {F:Type u} {n:Nat}

def encode (N:Numbering F n) (x:Class F) : Fin (2*n) :=
  ⟨if x.1 then n+(N.index x.2).val else (N.index x.2).val,by have:=(N.index x.2).isLt;split<;>omega⟩

def decode (N:Numbering F n) (z:Fin (2*n)) : Class F :=
  if h:z.val<n then (false,N.value ⟨z.val,h⟩) else (true,N.value ⟨z.val-n,by have:=z.isLt;omega⟩)

theorem decode_encode (N:Numbering F n) (x:Class F) : decode N (encode N x)=x := by
  obtain ⟨side,i⟩:=x
  cases side
  · simp [encode,decode,(N.index i).isLt,N.right]
  · have big:¬n+(N.index i).val<n:=by omega
    simp [encode,decode,big,N.right]

theorem encode_decode (N:Numbering F n) (i:Fin (2*n)) : encode N (decode N i)=i := by
  apply Fin.ext
  by_cases h:i.val<n <;> simp [encode,decode,h,N.left] <;> omega

private noncomputable def slot (N:Numbering F n) (i:F) (j:Fin (n+1)) : Sum {x:F//x≠i} Bool := by
  classical
  exact if h:j.val<n then
    let x:=N.value ⟨j.val,h⟩
    if e:x=i then .inr false else .inl ⟨x,e⟩
  else .inr true

private def serial (N:Numbering F n) (i:F) : Sum {x:F//x≠i} Bool→Fin (n+1)
  | .inl j => ⟨(N.index j.val).val,by have:=(N.index j.val).isLt;omega⟩
  | .inr false => ⟨(N.index i).val,by have:=(N.index i).isLt;omega⟩
  | .inr true => ⟨n,by omega⟩

private theorem serial_slot (N:Numbering F n) (i:F) (j:Fin (n+1)) : serial N i (slot N i j)=j := by
  classical
  apply Fin.ext
  by_cases h:j.val<n
  · simp only [slot,dif_pos h]
    split
    · rename_i e
      change (N.index i).val=j.val
      rw [←e,N.left]
    · change (N.index (N.value ⟨j.val,h⟩)).val=j.val
      rw [N.left]
  · simp only [slot,dif_neg h,serial]
    have:=j.isLt;omega

private theorem slot_serial (N:Numbering F n) (i:F) (u:Sum {x:F//x≠i} Bool) : slot N i (serial N i u)=u := by
  classical
  cases u with
  | inl x =>
    obtain ⟨x,h⟩:=x
    simp [slot,serial,(N.index x).isLt,N.right,h]
  | inr b => cases b <;> simp [slot,serial,(N.index i).isLt,N.right]

private theorem count_filter (xs:List A) (P:A→Bool) : (xs.filter P).length=xs.countP P := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases h:P x=true <;> simp [h,ih]

private theorem count (P:Fin q→Prop) [DecidablePred P] (f:Fin k→Fin q) (inj:∀ i j,f i=f j→i=j)
    (image:∀ i,P i↔∃ j,f j=i) : (List.finRange q).countP (fun i=>decide (P i))=k := by
  let xs:=(List.finRange q).filter (fun i=>decide (P i))
  have nd:((List.finRange k).map f).Nodup := List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h e=>h (inj _ _ e)))
  have perm:= (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange q).filter (fun i=>decide (P i)))).mpr (fun i=>by
    simp [image i,List.mem_finRange])
  have len:=perm.length_eq
  simpa only [List.length_map,List.length_finRange,count_filter] using len.symm

/-- Explicit enumeration of the n+1 neighboring classes. -/
theorem class_slots (N:Numbering F n) (f g:F→F) (fg:∀ i,f (g i)=i) (gf:∀ i,g (f i)=i) (free:∀ i,f i≠i)
    (r:Fin (2*n)) : ∃ code:Fin (n+1)→Fin (2*n),
      (∀ a b,code a=code b→a=b) ∧ ∀ j,Edge f (decode N r) (decode N j) ↔ ∃ a,code a=j := by
  let row:=decode N r
  let raw:=neighbor f g row.1 row.2
  let code (u:Fin (n+1)):=encode N (raw (slot N row.2 u))
  have inj (u v:Fin (n+1)) (e:code u=code v) : u=v := by
    have equality:raw (slot N row.2 u)=raw (slot N row.2 v) :=
      (decode_encode N _).symm.trans ((congrArg (decode N) e).trans (decode_encode N _))
    have same:=neighbor_injective f g fg free _ _ _ _ equality
    exact (serial_slot N row.2 u).symm.trans ((congrArg (serial N row.2) same).trans (serial_slot N row.2 v))
  refine ⟨code,inj,?_⟩
  intro j
  change Edge f (row.1,row.2) (decode N j) ↔ _
  rw [neighbor_image f g fg gf]
  constructor
  · rintro ⟨u,e⟩
    refine ⟨serial N row.2 u,?_⟩
    change encode N (raw (slot N row.2 (serial N row.2 u)))=j
    rw [slot_serial]
    exact (congrArg (encode N) e).trans (encode_decode N _)
  · rintro ⟨u,e⟩
    exact ⟨slot N row.2 u,(decode_encode N _).symm.trans (congrArg (decode N) e)⟩

/-- The lifted two-clique construction has n+1 available class targets
at each of the 2n classes, independently of the field labeling. -/
theorem class_degree (N:Numbering F n) (f g:F→F) (fg:∀ i,f (g i)=i) (gf:∀ i,g (f i)=i) (free:∀ i,f i≠i)
    (r:Fin (2*n)) [D:DecidablePred (fun j=>Edge f (decode N r) (decode N j))] :
    (List.finRange (2*n)).countP (fun j=>@decide _ (D j))=n+1 := by
  obtain ⟨code,inj,image⟩:=class_slots N f g fg gf free r
  exact count (fun j=>Edge f (decode N r) (decode N j)) code inj image

#print axioms class_slots

#print axioms decode_encode
#print axioms encode_decode
#print axioms class_degree
end Ramsey552.ProductIndex
