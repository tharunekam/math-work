module
prelude
public import FrontierFutureWitness

@[expose] public section
namespace Erdos41.FrontierPrimitiveRelation
open FrontierSaturatedWitness

/-- A shortened collision has k copies of the excluded x and equally
many terms on both sides, up to three. The old supports need not yet be disjoint. -/
def Relation (P : Nat → Prop) (x k : Nat) (u v : List Nat) : Prop :=
  0<k ∧ k+u.length=v.length ∧ v.length≤3 ∧ k*x+u.sum=v.sum ∧
    PrefixTransplant.Supported P u ∧ PrefixTransplant.Supported P v

def Disjoint (u v : List Nat) : Prop := ∀a∈u,a∉v

private theorem cancel (P : Nat → Prop) (x k n : Nat) (u v : List Nat) (length : u.length=n)
    (h : Relation P x k u v) : ∃u' v',Relation P x k u' v' ∧ Disjoint u' v' := by
  induction n using Nat.strongRecOn generalizing u v with
  | ind n ih =>
    by_cases common : ∃a,a∈u ∧ a∈v
    · obtain ⟨a,ua,va⟩ := common
      have pu := List.perm_cons_erase ua
      have pv := List.perm_cons_erase va
      have lu := pu.length_eq
      have lv := pv.length_eq
      have su := pu.sum_nat
      have sv := pv.sum_nat
      simp only [List.length_cons] at lu lv
      simp only [List.sum_cons] at su sv
      obtain ⟨pos,len,cap,eq,hu,hv⟩ := h
      apply ih (u.erase a).length (by omega) (u.erase a) (v.erase a) rfl
      exact ⟨pos,by omega,by omega,by omega,
        fun _ ma => hu _ (List.mem_of_mem_erase ma),fun _ ma => hv _ (List.mem_of_mem_erase ma)⟩
    · exact ⟨u,v,h,fun a ha hb => common ⟨a,ha,hb⟩⟩

theorem reduced {P : Nat → Prop} {x : Nat} (h : Obstructs P x) :
    ∃k u v,Relation P x k u v ∧ Disjoint u v := by
  rcases h with ⟨a,b,c,d,e,ha,hb,hc,hd,he,eq⟩|⟨a,c,d,e,ha,hc,hd,he,eq⟩|⟨c,d,e,hc,hd,he,eq⟩
  · refine ⟨1,cancel P x 1 2 [a,b] [c,d,e] rfl ?_⟩
    refine ⟨by decide,rfl,by simp,?_,?_,?_⟩
    · simp only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.one_mul]; omega
    · intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl <;> assumption
    · intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
  · refine ⟨2,cancel P x 2 1 [a] [c,d,e] rfl ?_⟩
    refine ⟨by decide,rfl,by simp,?_,?_,?_⟩
    · simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega
    · intro z hz; simpa only [List.mem_singleton.mp hz] using ha
    · intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
  · refine ⟨3,cancel P x 3 0 [] [c,d,e] rfl ?_⟩
    refine ⟨by decide,rfl,by simp,?_,by intro z hz; simp at hz,?_⟩
    · simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega
    · intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl <;> assumption

private theorem short_perm {P : Nat → Prop} (valid : PrefixTransplant.B3 P) {seed : Nat} (present : P seed)
    {l r : List Nat} (lmem : PrefixTransplant.Supported P l) (rmem : PrefixTransplant.Supported P r)
    (len : l.length=r.length) (cap : l.length≤3) (eq : l.sum=r.sum) : l.Perm r := by
  let pad := List.replicate (3-l.length) seed
  have pre (s : List Nat) (hs : PrefixTransplant.Supported P s) : PrefixTransplant.Supported P (pad++s) := by
    intro a ha
    rcases List.mem_append.mp ha with left|right
    · exact (List.eq_of_mem_replicate left) ▸ present
    · exact hs a right
  apply (List.perm_append_left_iff pad).mp
  apply valid _ _ (pre l lmem) (pre r rmem)
  · simp only [pad,List.length_append,List.length_replicate]; omega
  · simp only [pad,List.length_append,List.length_replicate]; omega
  · simp only [List.sum_append,eq]

/-- A shortened certificate still proves exclusion even after every
common old occurrence has been removed. -/
theorem sound {P : Nat → Prop} {x k : Nat} {u v : List Nat} (valid : PrefixTransplant.B3 P)
    (h : Relation (fun a => P a ∧ a≠x) x k u v) : ¬P x := by
  intro px
  obtain ⟨pos,len,cap,eq,hu,hv⟩ := h
  let l := List.replicate k x ++ u
  have lm : PrefixTransplant.Supported P l := by
    intro a ha
    rcases List.mem_append.mp ha with rep|old
    · exact (List.eq_of_mem_replicate rep) ▸ px
    · exact (hu a old).1
  have p := short_perm valid px lm (fun a ha => (hv a ha).1)
    (by simp [l,len]) (by simp only [l,List.length_append,List.length_replicate]; omega)
    (by simpa [l] using eq)
  have xl : x∈l := List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
  exact (hv x (p.mem_iff.mp xl)).2 rfl

end Erdos41.FrontierPrimitiveRelation
#print axioms Erdos41.FrontierPrimitiveRelation.reduced
#print axioms Erdos41.FrontierPrimitiveRelation.sound

