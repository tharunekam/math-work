module
prelude
public import FrontierPositiveObstructions
public import FrontierGreedyGrowth

@[expose] public section
namespace Erdos41.FrontierObservation

/-- A finite positive observation either contains x, detects a triple-sum
collision on adding x, or still leaves both possibilities open. -/
def classify (r : List Nat) (x : Nat) : Option Bool :=
  if x∈r then some true else if FrontierGreedyGrowth.allowed r x then none else some false

private theorem subset_valid {P Q : Nat → Prop} (valid : PrefixTransplant.B3 Q)
    (sub : ∀z,P z → Q z) : PrefixTransplant.B3 P :=
  fun u v hu hv => valid u v (fun z hz => sub z (hu z hz)) (fun z hz => sub z (hv z hz))

/-- Every returned decision is already correct for the entire ambient set. -/
theorem sound {P : Nat → Prop} (valid : PrefixTransplant.B3 P)
    {r : List Nat} {s : Nat} (seed : s∈r) (sub : PrefixTransplant.Supported P r) (x : Nat) :
    (classify r x=some true → P x) ∧ (classify r x=some false → ¬P x) := by
  by_cases seen : x∈r
  · simp [classify,seen,sub x seen]
  · cases yes : FrontierGreedyGrowth.allowed r x with
    | true => simp [classify,seen,yes]
    | false =>
      have miss : ¬P x := by
        intro present
        have extended : PrefixTransplant.B3 (fun z => z∈x::r) :=
          subset_valid valid (fun z hz => (List.mem_cons.mp hz).elim (fun eq => eq ▸ present) (sub z))
        have good := (FrontierGreedyGrowth.allowed_iff seed (subset_valid valid sub) x).mpr ⟨seen,extended⟩
        simp [yes] at good
      simp [classify,seen,yes,miss]

private theorem measured {P : Nat → Prop} (seen : Nat → List Nat)
    (grow : ∀h k,h≤k → ∀z∈seen h,z∈seen k) (complete : ∀z,P z → ∃h,z∈seen h)
    (r : List Nat) (sub : PrefixTransplant.Supported P r) : ∃H,∀z∈r,z∈seen H := by
  induction r with
  | nil => exact ⟨0,by simp⟩
  | cons a r ih =>
    obtain ⟨k,atK⟩ := complete a (sub a (by simp))
    obtain ⟨n,atN⟩ := ih (fun z hz => sub z (List.mem_cons_of_mem _ hz))
    refine ⟨max k n,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact grow k _ (Nat.le_max_left _ _) z atK
    · exact grow n _ (Nat.le_max_right _ _) z (atN z hz)

/-- Every enumeration by nested positive observations of a maximal nonempty
B₃ set yields an eventually conclusive uniform decision on each finite interval. The
incoming observations can list positive members in any order. -/
theorem complete {P : Nat → Prop} (valid : PrefixTransplant.B3 P)
    (maximal : ∀x,¬P x → ¬PrefixTransplant.B3 (fun z => z=x ∨ P z))
    (seen : Nat → List Nat) {s : Nat} (seed : s∈seen 0)
    (old : ∀h,PrefixTransplant.Supported P (seen h))
    (grow : ∀h k,h≤k → ∀z∈seen h,z∈seen k) (enumerates : ∀z,P z → ∃h,z∈seen h)
    (N : Nat) :
    ∃H,∀h,H≤h → ∀x,x≤N →
      (P x → classify (seen h) x=some true) ∧ (¬P x → classify (seen h) x=some false) := by
  have one (x : Nat) : ∃H,∀h,H≤h →
      (P x → classify (seen h) x=some true) ∧ (¬P x → classify (seen h) x=some false) := by
    by_cases px : P x
    · obtain ⟨H,atH⟩ := enumerates x px
      exact ⟨H,fun h later => ⟨fun _ => by simp [classify,grow H h later x atH],fun no => False.elim (no px)⟩⟩
    · obtain ⟨r,_,sub,bad⟩ := FrontierSaturatedWitness.finite_collision (old 0 s seed) (maximal x px)
      obtain ⟨H,all⟩ := measured seen grow enumerates r sub
      refine ⟨H,fun h later => ⟨fun yes => False.elim (px yes),fun _ => ?_⟩⟩
      have absent : x∉seen h := fun hit => px (old h x hit)
      have no : FrontierGreedyGrowth.allowed (seen h) x=false := by
        cases bit : FrontierGreedyGrowth.allowed (seen h) x with
        | false => rfl
        | true =>
          have seedH := grow 0 h (Nat.zero_le _) s seed
          have ext := ((FrontierGreedyGrowth.allowed_iff seedH (subset_valid valid (old h)) x).mp bit).2
          apply False.elim (bad (subset_valid ext ?_))
          intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · simp
          · exact List.mem_cons_of_mem _ (grow H h later z (all z hz))
      simp [classify,absent,no]
  induction N with
  | zero =>
    obtain ⟨H,hh⟩ := one 0
    refine ⟨H,fun h lh x hx => ?_⟩
    have eq : x=0 := by omega
    exact eq ▸ hh h lh
  | succ n ih =>
    obtain ⟨A,ha⟩ := ih
    obtain ⟨B,hb⟩ := one (n+1)
    refine ⟨max A B,fun h lh x hx => ?_⟩
    by_cases e : x=n+1
    · exact e ▸ hb h (Nat.le_trans (Nat.le_max_right _ _) lh)
    · exact ha h (Nat.le_trans (Nat.le_max_left _ _) lh) x (by omega)

end Erdos41.FrontierObservation
#print axioms Erdos41.FrontierObservation.sound
#print axioms Erdos41.FrontierObservation.complete
