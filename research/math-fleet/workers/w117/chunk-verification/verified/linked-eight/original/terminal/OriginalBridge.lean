import KernelBridge
import PureCut

namespace GreenHitting
open Green17Bridge

def extend (f : Nat → Bool) (i : Nat) : Bool :=
  if i < 278 then f i else decide (i = 278)

private theorem ap_mem {m a d : Nat} (pol : Bool) (hd : 0 < d) (hd' : d ≤ 277/m)
    (he : a+m*d<278) : apClause m pol a d ∈ apClauses m pol := by
  apply List.mem_flatMap.mpr
  refine ⟨d-1, List.mem_range.mpr (by omega), ?_⟩
  have hd1 : d-1+1=d := by omega
  apply List.mem_map.mpr
  exact ⟨a, List.mem_range.mpr (by rw [hd1]; omega), by rw [hd1]⟩

private theorem parts (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    (∀ c ∈ apClauses 2 false, Green17Bridge.CNF.Clause.eval f c = true) ∧
    (∀ c ∈ apClauses 16 true, Green17Bridge.CNF.Clause.eval f c = true) ∧
    (∀ c ∈ pairClauses, Green17Bridge.CNF.Clause.eval f c = true) ∧
    f 277 = false ∧ f 276 = false ∧ witnessClause.eval f = true := by
  simp only [Green17Bridge.CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true,
    List.mem_append, or_imp, forall_and, List.mem_cons, List.not_mem_nil, or_false] at hf
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, ?_, ?_⟩
  · simpa using hf.2.2.2.1 _ rfl
  · simpa using hf.2.2.2.2.1 _ rfl
  · exact hf.2.2.2.2.2 _ rfl

theorem noTriple_of_cnf {f : Nat → Bool} (hf : counterexampleCNF.eval f = true) :
    NoTriple (extend f) := by
  obtain ⟨hr, _, hp, _, _, _⟩ := parts f hf
  intro a d hd ha hb hc
  have he : a+2*d ≤ 278 := by
    by_contra! h
    simp [extend, show ¬a+2*d<278 by omega, show a+2*d≠278 by omega] at hc
  have hfa : f a = true := by simpa [extend,show a<278 by omega] using ha
  have hfb : f (a+d) = true := by simpa [extend,show a+d<278 by omega] using hb
  by_cases hl : a+2*d<278
  · have hfc : f (a+2*d) = true := by simpa [extend,hl] using hc
    have hcl := hr _ (ap_mem false hd (by omega : d≤277/2) hl)
    change ((f (a+0*d) == false) || ((f (a+1*d) == false) ||
      ((f (a+2*d) == false) || false))) = true at hcl
    simp [hfa,hfb,hfc] at hcl
  · have hpm : pairClause d ∈ pairClauses := by
      refine List.mem_map.mpr ⟨d-1,List.mem_range.mpr (by omega),?_⟩
      rw [show d-1+1=d by omega]
    have hcl := hp _ hpm
    simp [pairClause,show 278-2*d=a by omega,show 278-d=a+d by omega,hfa,hfb] at hcl

theorem edges_of_cnf {f : Nat → Bool} (hf : counterexampleCNF.eval f = true) :
    HasEdges (extend f) := by
  obtain ⟨_, hlong, _, _, _, htail⟩ := parts f hf
  constructor
  · intro a d hd he
    have hcl := hlong _ (ap_mem true hd (by omega : d≤277/16) he)
    obtain ⟨l, hl, hval⟩ := List.any_eq_true.mp hcl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    have hj' := List.mem_range.mp hj
    have hmul : j*d ≤ 16*d := Nat.mul_le_mul_right d (by omega)
    refine ⟨a+j*d,List.mem_map.mpr ⟨j,hj,rfl⟩,?_⟩
    simpa [extend,show a+j*d<278 by omega] using hval
  · obtain ⟨l, hl, hval⟩ := List.any_eq_true.mp htail
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    have hj' := List.mem_range.mp hj
    refine ⟨261+j,List.mem_map.mpr ⟨j,hj,by simp⟩,?_⟩
    simpa [extend,show 261+j<278 by omega] using hval

theorem initial_of_cnf {f : Nat → Bool} (hf : counterexampleCNF.eval f = true) :
    initial.OK (extend f) := by
  obtain ⟨_, _, _, h277, h276, _⟩ := parts f hf
  apply initial_ok
  · simp [extend]
  · simpa [extend] using h276
  · simpa [extend] using h277

theorem red_set_excluded (fuel : Nat) (seeds data : List Nat)
    (hbound : ∀ x ∈ seeds, x < 278)
    (checked : visit fuel (assumeRed seeds) data = some [])
    (f : Nat → Bool) (hformula : counterexampleCNF.eval f = true) :
    ¬ ∀ x ∈ seeds, f x = true := by
  intro h
  have he : ∀ x ∈ seeds, extend f x = true := fun x hx => by
    simpa [extend,hbound x hx] using h x hx
  have no3 := noTriple_of_cnf hformula
  exact visit_sound no3 (edges_of_cnf hformula) fuel _ _ _
    (assume_ok no3 (initial_of_cnf hformula) seeds he) checked

end GreenHitting

#print axioms GreenHitting.noTriple_of_cnf
#print axioms GreenHitting.edges_of_cnf
#print axioms GreenHitting.initial_of_cnf
