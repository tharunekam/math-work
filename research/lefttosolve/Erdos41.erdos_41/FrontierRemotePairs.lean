module
prelude
public import FrontierAnnulusWidth

@[expose] public section
namespace Erdos41.FrontierRemotePairs
open FrontierPrimitiveRelation FrontierPrimitiveScales FrontierAnnulusWidth

private theorem supported {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    PrefixTransplant.Supported P [a,b,c] := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

theorem unique_gap {P : Nat → Prop} (valid : PrefixTransplant.B3 P) {a b c d s : Nat}
    (pa : P a) (pb : P b) (pc : P c) (pd : P d) (spos : 0<s) (ab : b=a+s) (cd : d=c+s) :
    a=c ∧ b=d := by
  have p := valid [a,b,c] [a,d,a] (supported pa pb pc) (supported pa pd pa) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have p2 := p.cons_inv
  have m := p2.mem_iff.mp (show b∈[b,c] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  omega

/-- For each fixed gap budget Y, every pair sufficiently far in a B₃
set is separated by more than Y, without any density hypothesis. -/
theorem separated {P : Nat → Prop} (valid : PrefixTransplant.B3 P) (Y : Nat) :
    ∃B,∀a b,P a → P b → B≤a → a<b → a+Y<b := by
  induction Y with
  | zero => exact ⟨0,fun a b _ _ _ lt => by omega⟩
  | succ Y ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases seen : ∃u v,P u ∧ P v ∧ v=u+(Y+1)
    · obtain ⟨u,v,pu,pv,uv⟩ := seen
      refine ⟨max B (u+1),fun a b pa pb ge ab => ?_⟩
      have lo := hB a b pa pb (Nat.le_trans (Nat.le_max_left _ _) ge) ab
      have up := Nat.le_trans (Nat.le_max_right B (u+1)) ge
      by_cases eq : b=a+(Y+1)
      · have got := unique_gap valid pa pb pu pv (by omega : 0<Y+1) eq uv
        omega
      · omega
    · refine ⟨B,fun a b pa pb ge ab => ?_⟩
      have lo := hB a b pa pb ge ab
      have neq : b≠a+(Y+1) := fun eq => seen ⟨a,b,pa,pb,eq⟩
      omega

theorem no_close {P : Nat → Prop} {B Y : Nat} {u v : List Nat}
    (separate : ∀a b,P a → P b → B≤a → a<b → a+2*Y<b)
    (left : ∀a∈u,P a) (right : ∀a∈v,P a)
    (tailU : ∀a∈u,Y<a → B≤a) (tailV : ∀a∈v,Y<a → B≤a) : ¬ClosePair Y u v := by
  rintro ⟨a,au,b,bv,ya,yb,neq,up,down⟩
  by_cases lt : a<b
  · have := separate a b (left a au) (right b bv) (tailU a au ya) lt
    omega
  · have := separate b a (right b bv) (left a au) (tailV b bv yb) (by omega)
    omega

/-- Beyond a threshold depending only on the B₃ set and Y, any primitive
exclusion supported below Y and in one sufficiently narrow remote interval
must give a genuine small displacement of two disjoint high pair sums. -/
theorem forced_pair_sums {P : Nat → Prop} (valid : PrefixTransplant.B3 P) (Y : Nat) :
    ∃B,∀T W x k (u v : List Nat),x≤Y → B≤T → 2*W+Y<T → W+2*Y<T →
    Relation (fun a => P a ∧ a≠x) x k u v → Disjoint u v →
    ((∃a∈u,3*Y<a) ∨ (∃a∈v,3*Y<a)) →
    (∀a∈high Y u,T≤a ∧ a≤T+W) → (∀a∈high Y v,T≤a ∧ a≤T+W) →
    (high Y u).length=2 ∧ (high Y v).length=2 ∧
      ∃b∈v,P b ∧ b≤Y ∧ b≠x ∧ x+(high Y u).sum=b+(high Y v).sum ∧
        (high Y u).sum≠(high Y v).sum := by
  obtain ⟨B,sep⟩ := separated valid (2*Y)
  refine ⟨B,fun T W x k u v hx bt t1 t2 rel disj distant ub vb => ?_⟩
  rcases concentrated hx t1 t2 rel disj distant ub vb with close|pairs
  · have tailU (a : Nat) (ha : a∈u) (ya : Y<a) : B≤a :=
      Nat.le_trans bt (ub a (List.mem_filter.mpr ⟨ha,decide_eq_true ya⟩)).1
    have tailV (a : Nat) (ha : a∈v) (ya : Y<a) : B≤a :=
      Nat.le_trans bt (vb a (List.mem_filter.mpr ⟨ha,decide_eq_true ya⟩)).1
    have contradiction := no_close sep (fun a ha => (rel.2.2.2.2.1 a ha).1)
      (fun a ha => (rel.2.2.2.2.2 a ha).1) tailU tailV close
    exact False.elim contradiction
  · exact pairs

end Erdos41.FrontierRemotePairs
#print axioms Erdos41.FrontierRemotePairs.unique_gap
#print axioms Erdos41.FrontierRemotePairs.separated
#print axioms Erdos41.FrontierRemotePairs.forced_pair_sums
