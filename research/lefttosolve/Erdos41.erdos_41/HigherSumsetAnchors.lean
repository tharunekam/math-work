module
prelude
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Sum
public import Init.Omega

@[expose] public section
namespace Erdos41.HigherSumsetAnchors

def Supported (P : Nat → Prop) (u : List Nat) : Prop := ∀z∈u,P z

def UniqueAt (P : Nat → Prop) (n : Nat) : Prop :=
  ∀u v : List Nat,Supported P u → Supported P v →
    u.length=n → v.length=n → u.sum=v.sum → u.Perm v

def InSum (P : Nat → Prop) (m x : Nat) : Prop :=
  ∃u : List Nat,Supported P u ∧ u.length=m ∧ u.sum=x

private theorem remove_one (u : List Nat) {a : Nat} (ha : a∈u) :
    ∃v : List Nat,v.length+1=u.length ∧ v.sum+a=u.sum ∧
      ∀z∈v,z∈u := by
  induction u with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with ab|tail
    · exact ⟨bs,by simp,by simp [ab,Nat.add_comm],
        fun z hz => List.mem_cons_of_mem _ hz⟩
    · obtain ⟨v,len,sum,sub⟩ := ih tail
      refine ⟨b::v,?_,?_,?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.sum_cons]; omega
      · intro z hz
        rcases List.mem_cons.mp hz with eq|inTail
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons.mpr (Or.inr (sub z inTail))

private theorem cons_supported {P : Nat → Prop} {u : List Nat} {a : Nat}
    (h : P a) (hs : Supported P u) : Supported P (a::u) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hu
  · exact h
  · exact hs _ hu

/-- Two distinct site anchors on a common translate of the m+1
sumset force membership in the m-sumset. -/
theorem shared {P : Nat → Prop} {m a b p q : Nat} (B : UniqueAt P (m+2))
    (ha : P a) (hb : P b) (ne : a≠b) (left : InSum P (m+1) p)
    (right : InSum P (m+1) q) (eq : p+b=q+a) :
    ∃z,InSum P m z ∧ z+a=p ∧ z+b=q := by
  obtain ⟨u,hu,lu,su⟩ := left
  obtain ⟨v,hv,lv,sv⟩ := right
  have perm := B (b::u) (a::v) (cons_supported hb hu) (cons_supported ha hv)
    (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
    (by simp only [List.sum_cons]; omega)
  have mem := perm.mem_iff.mpr (show a∈a::v from .head _)
  have inside : a∈u := (List.mem_cons.mp mem).resolve_left ne
  obtain ⟨w,len,sum,sub⟩ := remove_one u inside
  exact ⟨w.sum,⟨w,fun z hz => hu _ (sub _ hz),by omega,rfl⟩,by omega,by omega⟩

theorem offsite_unique {P : Nat → Prop} {m a b x : Nat} (B : UniqueAt P (m+2))
    (ha : P a) (hb : P b) (left : InSum P (m+1) (x+a))
    (right : InSum P (m+1) (x+b)) (missing : ¬InSum P m x) : a=b := by
  rcases Classical.em (a=b) with done|different
  · exact done
  · obtain ⟨z,hz,eq,_⟩ := shared B ha hb different left right (by omega)
    have zx : z=x := by omega
    exact False.elim (missing (zx ▸ hz))

end Erdos41.HigherSumsetAnchors
#print axioms Erdos41.HigherSumsetAnchors.shared
#print axioms Erdos41.HigherSumsetAnchors.offsite_unique
