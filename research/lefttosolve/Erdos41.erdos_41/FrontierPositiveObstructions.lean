module
prelude
public import FrontierSaturatedWitness

@[expose] public section
namespace Erdos41.FrontierPositiveObstructions
open FrontierSaturatedWitness

private theorem supported {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    PrefixTransplant.Supported P [a,b,c] := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

private theorem excludes {P : Nat → Prop} (valid : PrefixTransplant.B3 P)
    {x a b c d e : Nat} (px : P x) (pa : P a) (pb : P b)
    (hc : P c ∧ c≠x) (hd : P d ∧ d≠x) (he : P e ∧ e≠x)
    (eq : x+a+b=c+d+e) : False := by
  have perm := valid [x,a,b] [c,d,e] (supported px pa pb) (supported hc.1 hd.1 he.1)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have contains := perm.mem_iff.mp (show x∈[x,a,b] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at contains
  rcases contains with h|h|h
  · exact hc.2 h.symm
  · exact hd.2 h.symm
  · exact he.2 h.symm

/-- A positive obstruction supported exclusively on points other than x
certifies that x is absent from any B₃ set. -/
theorem sound {P : Nat → Prop} (valid : PrefixTransplant.B3 P) {x : Nat}
    (certificate : Obstructs (fun a => P a ∧ a≠x) x) : ¬P x := by
  intro present
  rcases certificate with ⟨a,b,c,d,e,ha,hb,hc,hd,he,eq⟩|
    ⟨a,c,d,e,ha,hc,hd,he,eq⟩|⟨c,d,e,hc,hd,he,eq⟩
  · exact excludes valid present ha.1 hb.1 hc hd he eq
  · exact excludes valid present present ha.1 hc hd he (by omega)
  · exact excludes valid present present present hc hd he (by omega)

/-- In a maximal nonempty B₃ set, membership in the complement is
equivalent to an existential certificate using at most five positive
membership facts at inputs other than x. -/
theorem excluded_iff {P : Nat → Prop} {s : Nat} (seed : P s) (valid : PrefixTransplant.B3 P)
    (maximal : ∀x,¬P x → ¬PrefixTransplant.B3 (fun a => a=x ∨ P a)) (x : Nat) :
    ¬P x ↔ Obstructs (fun a => P a ∧ a≠x) x := by
  refine ⟨fun missing => ?_,sound valid⟩
  have same : (fun a => P a ∧ a≠x)=P := by
    funext a
    apply propext
    constructor
    · exact And.left
    · exact fun pa => ⟨pa,fun eq => missing (eq ▸ pa)⟩
  rw [same]
  exact obstructs seed valid missing (maximal x missing)

/-- A normalized maximal cubic witness with positively certified exclusions and
an effectively bounded approximation to membership. -/
def Certificate (D : Nat) (f : Nat → Nat) : Prop :=
  f 0=0 ∧ (∀i j,i<j → f i<f j) ∧ (∀i,f i≤D*(i+1)^3) ∧
      PrefixTransplant.B3 (fun a => ∃i,f i=a) ∧
      (∀x,(¬∃i,f i=x) ↔ Obstructs (fun a => (∃i,f i=a) ∧ a≠x) x) ∧
      (∀N,∃H,∀h,H≤h → ∀x,x≤N → (CubicLimitMembership.memberGuess D h x=true ↔ ∃i,f i=x)) ∧
      ∀x H,FrontierMindChanges.changes (fun h => CubicLimitMembership.memberGuess D h x) H<
        FrontierMindChanges.capacity (fun t => D*t^3) 0 (x+1)

theorem cubic_witness
    (bounded : ∃D : Nat,∀n,FrontierMinimax.numerator (FrontierRationalMinimax.common n) n≤
      D*FrontierRationalMinimax.common n) :
    ∃(D : Nat) (f : Nat → Nat), Certificate D f := by
  obtain ⟨D,f,zero,inc,cap,hb,full,_,stable,changes⟩ := FrontierSaturatedWitness.cubic_witness bounded
  exact ⟨D,f,zero,inc,cap,hb,excluded_iff (s:=f 0) ⟨0,rfl⟩ hb full,stable,changes⟩

/-- The finite minimax stays bounded exactly if such a saturated witness exists. -/
theorem bounded_iff :
    (∃D : Nat,∀n,FrontierMinimax.numerator (FrontierRationalMinimax.common n) n≤
      D*FrontierRationalMinimax.common n) ↔ ∃(D : Nat) (f : Nat → Nat),Certificate D f := by
  refine ⟨cubic_witness,?_⟩
  rintro ⟨D,f,_,inc,cap,hb,_,_,_⟩
  have live := (FrontierCanonicalCounterexample.exact (fun i => D*i^3)).mpr ⟨f,inc,cap,hb⟩
  exact CubicLimitCounterexample.bounded_minimax_iff.mpr ⟨D,FrontierLimitPath.witness live⟩

end Erdos41.FrontierPositiveObstructions
#print axioms Erdos41.FrontierPositiveObstructions.bounded_iff
#print axioms Erdos41.FrontierPositiveObstructions.sound
#print axioms Erdos41.FrontierPositiveObstructions.excluded_iff
#print axioms Erdos41.FrontierPositiveObstructions.cubic_witness
