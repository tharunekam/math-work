import E19V3FixedBanks

namespace E19V3Eligibility
open E19ProceduralCensus E19LayerWitness E19AutomaticExtension E19V3FixedBanks

theorem all_iff {p : Family} {x : Nat} : x ∈ allCandidates p ↔ x ∈ candidates p :=
  List.mem_eraseDups.trans (List.mergeSort_perm (candidates p) (fun a b => decide (a ≤ b))).mem_iff

theorem triple_iff {p : Family} {x : Nat} :
    x ∈ triples p ↔ x ∈ candidates p ∧ (points x).length = 3 := by
  simp only [triples,List.mem_filter,all_iff,beq_iff_eq]

theorem crossed_iff {p : Family} {x : Nat} :
    x ∈ crossed p ↔ x ∈ candidates p ∧ (points x).length = 4 ∧
      ∀ y ∈ p, (x &&& y) ≠ 0 := by
  simp only [crossed,List.mem_filter,Bool.and_eq_true,all_iff,beq_iff_eq,List.all_eq_true,bne_iff_ne]

theorem matching_iff {p : Family} : hasThree p = true ↔
    ∃ x ∈ p, ∃ y ∈ p, ∃ z ∈ p, (x &&& y) = 0 ∧ (x &&& z) = 0 ∧ (y &&& z) = 0 := by
  simp only [hasThree,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    Nat.and_or_distrib_right,Nat.or_eq_zero_iff]
  constructor
  · rintro ⟨x,hx,y,hy,xy,z,hz,xz,yz⟩
    exact ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩
  · rintro ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩
    exact ⟨x,hx,y,hy,xy,z,hz,xz,yz⟩

theorem no_matching_iff {p : Family} {x : Nat} :
    x ∈ noMatching p ↔ x ∈ candidates p ∧ (points x).length = 3 ∧
      hasThree (x :: p) = false := by
  simp only [noMatching,List.mem_filter,triple_iff,Bool.not_eq_true',and_assoc]

end E19V3Eligibility
#print axioms E19V3Eligibility.triple_iff
#print axioms E19V3Eligibility.crossed_iff
#print axioms E19V3Eligibility.matching_iff
#print axioms E19V3Eligibility.no_matching_iff
