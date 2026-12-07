import ThirdGradeSoundness

namespace Erdos132.ThirdGradeKernel
open Finset

theorem matches_symmetric (m d : Nat) (p q : Pin) : matches m d p q=matches m d q p := by
  have h : (p.horizontal-q.horizontal)^2+(p.radical.natAbs:ℤ)+(q.radical.natAbs:ℤ) =
      (q.horizontal-p.horizontal)^2+(q.radical.natAbs:ℤ)+(p.radical.natAbs:ℤ) := by ring
  simp only [matches,h,mul_comm p.radical q.radical]

def ordered (m d : Nat) (C : Finset Pin) : Nat :=
  (C.offDiag.filter (fun e => matches m d e.1 e.2=true)).card

private theorem add_vertex (m d : Nat) (p : Pin) (chosen : List Pin) :
    ordered m d (p::chosen).toFinset ≤ ordered m d chosen.toFinset +
      2*(chosen.filter (matches m d p)).length := by
  classical
  let C := chosen.toFinset
  let H := (chosen.filter (matches m d p)).toFinset
  let ok (e : Pin×Pin) := matches m d e.1 e.2=true
  have first : ((({p}:Finset Pin) ×ˢ C).filter ok) ⊆ ({p}:Finset Pin) ×ˢ H := by
    rintro ⟨a,b⟩ hp
    obtain ⟨h,eq⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain rfl : a=p := mem_singleton.mp ha
    exact mem_product.mpr ⟨mem_singleton_self _, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_toFinset.mp hb,eq⟩)⟩
  have last : ((C ×ˢ ({p}:Finset Pin)).filter ok) ⊆ H ×ˢ ({p}:Finset Pin) := by
    rintro ⟨a,b⟩ hp
    obtain ⟨h,eq⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain rfl : b=p := mem_singleton.mp hb
    exact mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp ha,(matches_symmetric m d p a).trans eq⟩),mem_singleton_self _⟩
  have hcap : H.card≤(chosen.filter (matches m d p)).length := List.toFinset_card_le _
  have fcap : ((({p}:Finset Pin) ×ˢ C).filter ok).card ≤ H.card := by
    simpa using card_le_card first
  have lcap : ((C ×ˢ ({p}:Finset Pin)).filter ok).card ≤ H.card := by
    simpa using card_le_card last
  change ordered m d (insert p C) ≤ ordered m d C+_
  by_cases mem : p∈C
  · rw [insert_eq_of_mem mem]
    omega
  · unfold ordered
    change (((insert p C).offDiag).filter ok).card ≤ (C.offDiag.filter ok).card+_
    rw [offDiag_insert mem,filter_union,filter_union]
    have u₁ := card_union_le (C.offDiag.filter ok) ((({p}:Finset Pin) ×ˢ C).filter ok)
    have u₂ := card_union_le ((C.offDiag.filter ok) ∪ ((({p}:Finset Pin) ×ˢ C).filter ok))
      ((C ×ˢ ({p}:Finset Pin)).filter ok)
    omega

theorem ordered_extensions (m d : Nat) (chosen wanted : List Pin) :
    ordered m d (wanted.reverse++chosen).toFinset ≤
      ordered m d chosen.toFinset+2*added m d chosen wanted := by
  induction wanted generalizing chosen with
  | nil => simp [added]
  | cons p ps ih =>
    have step := add_vertex m d p chosen
    have rec := ih (p::chosen)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,added]
    omega

theorem anchors_ordered (m d : Nat) (hm : 0<m) :
    ordered m d ([⟨0,0⟩,⟨2*(m:ℤ),0⟩]:List Pin).toFinset ≤
      2*(if m=d then 1 else 0) := by
  classical
  let a : Pin := ⟨0,0⟩
  let b : Pin := ⟨2*(m:ℤ),0⟩
  have ne : a≠b := by
    intro eq
    have t := congrArg Pin.horizontal eq
    change (0:ℤ)=2*(m:ℤ) at t
    omega
  have hit : matches m d a b=true → m=d := by
    intro h
    simp only [matches,a,b,Bool.and_eq_true,decide_eq_true_eq] at h
    have root := h.1
    norm_num at root
    have mp : 0<(m:ℤ) := by exact_mod_cast hm
    have factor : (0-2*(m:ℤ))^2-4*(m:ℤ)*d = 0 := by nlinarith
    have prod : (m:ℤ)*((m:ℤ)-d)=0 := by nlinarith [factor]
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (ne_of_gt mp))
    exact_mod_cast eq
  let C := ([a,b]:List Pin).toFinset
  have pairs : C.offDiag = {(a,b),(b,a)} := by
    ext ⟨u,v⟩
    simp only [C,List.toFinset_cons,List.toFinset_nil,mem_offDiag,mem_insert,mem_singleton,
      not_mem_empty,or_false,Prod.mk.injEq]
    aesop
  change (C.offDiag.filter (fun e => matches m d e.1 e.2=true)).card≤_
  rw [pairs]
  by_cases same : m=d
  · rw [if_pos same]
    exact (card_filter_le ..).trans (by simp)
  · have hn : matches m d a b=false := Bool.eq_false_iff.mpr (fun he => same (hit he))
    have hr : matches m d b a=false := (matches_symmetric m d b a).trans hn
    simp [hn,hr,same]

#print axioms ordered_extensions
#print axioms anchors_ordered
end Erdos132.ThirdGradeKernel
