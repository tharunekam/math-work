module
prelude
public import FrontierBackwardGreedy

@[expose] public section
namespace Erdos41.FrontierSignedPatterns
open FrontierBackwardGreedy

/-- Four possible signed values on five ordered earlier members. -/
def values (a b c d m : Nat) : List Nat :=
  [m+(c+d-(a+b)), m+(b+d-(a+c)), m+((a+d-(b+c))+(b+c-(a+d))), b+c+d-(a+m)]

def Five (P : Nat → Prop) (x : Nat) : Prop :=
  ∃a b c d m, P a ∧ P b ∧ P c ∧ P d ∧ P m ∧
    a≤b ∧ b≤c ∧ c≤d ∧ d≤m ∧ m<x ∧ x∈values a b c d m

def Four (P : Nat → Prop) (x : Nat) : Prop :=
  ∃a b c d,P a ∧ P b ∧ P c ∧ P d ∧ a≤b ∧ b≤c ∧ c≤d ∧ d<x ∧ x=(b+c+d-a)/2

private theorem reorder_two {P : Nat → Prop} (a b : Nat) (ha : P a) (hb : P b) :
    ∃u v,P u ∧ P v ∧ u≤v ∧ u+v=a+b := by
  by_cases h : a≤b
  · exact ⟨a,b,ha,hb,h,rfl⟩
  · exact ⟨b,a,hb,ha,by omega,by omega⟩

private theorem reorder_three {P : Nat → Prop} (a b c : Nat) (ha : P a) (hb : P b) (hc : P c) :
    ∃u v w,P u ∧ P v ∧ P w ∧ u≤v ∧ v≤w ∧ u+v+w=a+b+c := by
  obtain ⟨u,v,hu,hv,uv,h⟩ := reorder_two a b ha hb
  by_cases left : c≤u
  · exact ⟨c,u,v,hc,hu,hv,left,uv,by omega⟩
  by_cases right : v≤c
  · exact ⟨u,v,c,hu,hv,hc,uv,right,by omega⟩
  exact ⟨u,c,v,hu,hc,hv,by omega,by omega,by omega⟩

private theorem signed {P : Nat → Prop} {x a b c d e : Nat} (ha : P a ∧ a<x) (hb : P b ∧ b<x)
    (hc : P c ∧ c<x) (hd : P d ∧ d<x) (he : P e ∧ e<x)
    (ab : a≤b) (cd : c≤d) (de : d≤e) (eq : x+a+b=c+d+e) : Five P x := by
  by_cases ord1 : a≤c
  · by_cases ord2 : b≤c
    · refine ⟨a,b,c,d,e,ha.1,hb.1,hc.1,hd.1,he.1,by omega,by omega,by omega,by omega,he.2,?_⟩
      simp only [values,List.mem_cons,List.not_mem_nil,or_false]
      omega
    · by_cases ord3 : b≤d
      · refine ⟨a,c,b,d,e,ha.1,hc.1,hb.1,hd.1,he.1,by omega,by omega,by omega,by omega,he.2,?_⟩
        simp only [values,List.mem_cons,List.not_mem_nil,or_false]
        omega
      · by_cases ord4 : b≤e
        · refine ⟨a,c,d,b,e,ha.1,hc.1,hd.1,hb.1,he.1,by omega,by omega,by omega,by omega,he.2,?_⟩
          simp only [values,List.mem_cons,List.not_mem_nil,or_false]
          omega
        · refine ⟨a,c,d,e,b,ha.1,hc.1,hd.1,he.1,hb.1,by omega,by omega,by omega,by omega,hb.2,?_⟩
          simp only [values,List.mem_cons,List.not_mem_nil,or_false]
          omega
  · by_cases ord5 : a≤d
    · by_cases ord6 : b≤d
      · refine ⟨c,a,b,d,e,hc.1,ha.1,hb.1,hd.1,he.1,by omega,by omega,by omega,by omega,he.2,?_⟩
        simp only [values,List.mem_cons,List.not_mem_nil,or_false]
        omega
      · by_cases ord7 : b≤e
        · refine ⟨c,a,d,b,e,hc.1,ha.1,hd.1,hb.1,he.1,by omega,by omega,by omega,by omega,he.2,?_⟩
          simp only [values,List.mem_cons,List.not_mem_nil,or_false]
          omega
        · refine ⟨c,a,d,e,b,hc.1,ha.1,hd.1,he.1,hb.1,by omega,by omega,by omega,by omega,hb.2,?_⟩
          simp only [values,List.mem_cons,List.not_mem_nil,or_false]
          omega
    · by_cases ord8 : a≤e
      · by_cases ord9 : b≤e
        · refine ⟨c,d,a,b,e,hc.1,hd.1,ha.1,hb.1,he.1,by omega,by omega,by omega,by omega,he.2,?_⟩
          simp only [values,List.mem_cons,List.not_mem_nil,or_false]
          omega
        · refine ⟨c,d,a,e,b,hc.1,hd.1,ha.1,he.1,hb.1,by omega,by omega,by omega,by omega,hb.2,?_⟩
          simp only [values,List.mem_cons,List.not_mem_nil,or_false]
          omega
      · refine ⟨c,d,e,a,b,hc.1,hd.1,he.1,ha.1,hb.1,by omega,by omega,by omega,by omega,hb.2,?_⟩
        simp only [values,List.mem_cons,List.not_mem_nil,or_false]
        omega

theorem normal {P : Nat → Prop} {x : Nat} (hit : ByEarlier P x) : Five P x ∨ Four P x := by
  rcases hit with ⟨a,b,c,d,e,ha,hb,hc,hd,he,eq⟩|⟨a,c,d,e,ha,hc,hd,he,eq⟩
  · obtain ⟨a',b',pa,pb,ab,sumab⟩ := reorder_two (P:=fun z => P z ∧ z<x) a b ha hb
    obtain ⟨c',d',e',pc,pd,pe,cd,de,sumcde⟩ := reorder_three (P:=fun z => P z ∧ z<x) c d e hc hd he
    exact Or.inl (signed pa pb pc pd pe ab cd de (by omega))
  · obtain ⟨b,c',d',pb,pc,pd,bc,cd,sum⟩ := reorder_three (P:=fun z => P z ∧ z<x) c d e hc hd he
    exact Or.inr ⟨a,b,c',d',ha.1,pb.1,pc.1,pd.1,by have := pd.2; omega,bc,cd,pd.2,by omega⟩

theorem greedy {x : Nat} (missing : ¬Member x) : Five Member x ∨ Four Member x :=
  normal ((backward_iff x).mp missing)

end Erdos41.FrontierSignedPatterns
#print axioms Erdos41.FrontierSignedPatterns.normal
#print axioms Erdos41.FrontierSignedPatterns.greedy

