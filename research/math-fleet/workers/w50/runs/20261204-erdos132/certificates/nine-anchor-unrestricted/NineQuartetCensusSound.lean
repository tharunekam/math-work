import NineQuartetCensus

namespace Erdos132.NineQuartetCensus

theorem alternatives (d : Table) (checked : d.checked=true) {i j k l : Nat}
    (ij : i<j) (jk : j<k) (kl : k<l) (last : l<d.newSites) :
    (∃ a b,a<16 ∧ b<16 ∧ d.oldLabels≤a ∧ d.oldLabels≤b ∧ a≠b ∧
      0<d.frequency i j k l a ∧ 0<d.frequency i j k l b ∧
      (6≤d.oldLabels ∨ ∃ c,c<16 ∧ d.oldLabels≤c ∧ c≠a ∧ c≠b ∧ 0<d.frequency i j k l c)) ∨
    (∃ a b c,a<16 ∧ b<16 ∧ c<16 ∧ a≠b ∧ a≠c ∧ b≠c ∧ 0<d.frequency i j k l a ∧ d.frequency i j k l a≤13 ∧
      0<d.frequency i j k l b ∧ d.frequency i j k l b≤13 ∧
      0<d.frequency i j k l c ∧ d.frequency i j k l c≤13) := by
  have atL := List.all_eq_true.mp checked l (List.mem_range.mpr last)
  have atK := List.all_eq_true.mp atL k (List.mem_range.mpr kl)
  have atJ := List.all_eq_true.mp atK j (List.mem_range.mpr jk)
  have valid := List.all_eq_true.mp atJ i (List.mem_range.mpr ij)
  let code := d.certificate i j k l
  let a := digit code 0
  let b := digit code 1
  let c := digit code 2
  by_cases tag : code.testBit 12=true
  · have all : d.oldLabels≤a ∧ d.oldLabels≤b ∧ a≠b ∧
        0<d.frequency i j k l a ∧ 0<d.frequency i j k l b ∧
        (6≤d.oldLabels ∨ (d.oldLabels≤c ∧ c≠a ∧ c≠b ∧ 0<d.frequency i j k l c)) := by
      apply of_decide_eq_true
      simpa only [Table.good,show d.certificate i j k l=code from rfl,tag,if_pos rfl] using valid
    rcases all with ⟨ha,hb,ab,pa,pb,h⟩
    exact Or.inl ⟨a,b,digit_lt _ _,digit_lt _ _,ha,hb,ab,pa,pb,h.imp_right fun e => ⟨c,digit_lt _ _,e⟩⟩
  · right
    refine ⟨a,b,c,digit_lt _ _,digit_lt _ _,digit_lt _ _,of_decide_eq_true ?_⟩
    simpa only [Table.good,←show d.certificate i j k l=code from rfl,if_neg tag] using valid

end Erdos132.NineQuartetCensus
#print axioms Erdos132.NineQuartetCensus.alternatives
