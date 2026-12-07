module
prelude
public import PrefixTransplant
public import Init.Classical
public import Init.ByCases

@[expose] public section
namespace Erdos41.FiniteParetoRays

abbrev Ray := Nat → Nat

def Valid (a : Ray) : Prop :=
  (∀ i j,i<j → a i<a j) ∧ PrefixTransplant.B3 (fun x => ∃ i,a i=x)

/-- A fixed finite collection which realizes every finite initial system
of upper bounds contains a ray realizing them all. -/
theorem common (rays : List Ray) (d : Ray)
    (fits : ∀ n,∃ a∈rays,∀ i,i≤n → a i≤d i) :
    ∃ a∈rays,∀ i,a i≤d i := by
  classical
  induction rays with
  | nil =>
    obtain ⟨a,ha,_⟩ := fits 0
    exact False.elim (List.not_mem_nil ha)
  | cons a as ih =>
    by_cases all : ∀ i,a i≤d i
    · exact ⟨a,List.mem_cons_self,all⟩
    · have missing : ∃ i,¬ a i≤d i := by
        apply Classical.byContradiction
        intro none
        apply all
        intro i
        apply Classical.byContradiction
        intro bad
        exact none ⟨i,bad⟩
      obtain ⟨k,fail⟩ := missing
      have tail : ∀ n,∃ b∈as,∀ i,i≤n → b i≤d i := by
        intro n
        obtain ⟨b,hb,up⟩ := fits (max k n)
        rcases List.mem_cons.mp hb with eq|old
        · subst b
          exact False.elim (fail (up k (Nat.le_max_left _ _)))
        · exact ⟨b,old,fun i hi => up i (Nat.le_trans hi (Nat.le_max_right _ _))⟩
      obtain ⟨b,hb,good⟩ := ih tail
      exact ⟨b,List.mem_cons_of_mem a hb,good⟩

/-- When a finite family dominates every finite prefix coordinatewise, it
decides feasibility for every infinite rank deadline. -/
theorem deadline_iff (rays : List Ray) (legal : ∀ a∈rays,Valid a)
    (cover : ∀ s,Valid s → ∀ n,∃ a∈rays,∀ i,i≤n → a i≤s i) (d : Ray) :
    (∃ s,Valid s ∧ ∀i,s i≤d i) ↔ ∃ a∈rays,∀ i,a i≤d i := by
  constructor
  · rintro ⟨s,hs,sd⟩
    apply common rays d
    intro n
    obtain ⟨a,ha,le⟩ := cover s hs n
    exact ⟨a,ha,fun i hi => Nat.le_trans (le i hi) (sd i)⟩
  · rintro ⟨a,ha,fits⟩
    exact ⟨a,legal a ha,fits⟩

end Erdos41.FiniteParetoRays
#print axioms Erdos41.FiniteParetoRays.common
#print axioms Erdos41.FiniteParetoRays.deadline_iff
