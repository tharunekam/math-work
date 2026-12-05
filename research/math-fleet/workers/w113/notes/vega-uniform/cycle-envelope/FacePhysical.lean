import FaceExact
import RayMaskBits
import H1Bridge

open scoped BigOperators
open W113Vega13
open VegaC00Primitive

namespace VegaFaceMasks.Physical
noncomputable section

def support (m : Nat) : Finset Vertex :=
  Finset.univ.filter (fun v => bit m (FlatVega.flatten v).val = true)

private theorem mem_support (m : Nat) (v : Vertex) :
    v ∈ support m ↔ bit m (FlatVega.flatten v).val=true := by simp [support]

private theorem all_supports (I : Finset Vertex) : ∃ m : Fin 8192, support m.val=I := by
  obtain ⟨m,hm⟩ := VegaRayPolicies.MaskBits.represents
    (fun i => decide (FlatVega.flatten.symm i ∈ I))
  refine ⟨m,?_⟩
  ext v
  rw [mem_support,hm]
  simp

private theorem both_iff (a b : Bool) : both a b=true ↔ a=true ∧ b=true := by
  cases a <;> cases b <;> decide

private theorem guard_iff (a b : Bool) : either (no a) b=true ↔ (a=true → b=true) := by
  cases a <;> cases b <;> decide

private theorem forbid_iff (a b : Bool) : no (both a b)=true ↔ (a=true → b≠true) := by
  cases a <;> cases b <;> decide

private theorem every_iff (n : Nat) (f : Nat → Bool) :
    every n f=true ↔ ∀ i, i<n → f i=true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change both (every n f) (f n)=true ↔ _
    rw [both_iff,ih]
    constructor
    · rintro ⟨small,last⟩ i hi
      by_cases e : i=n
      · simpa only [e] using last
      · exact small i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega),h n (by omega)⟩

set_option maxRecDepth 32000 in
private theorem original_edge : ∀ i j : Fin 13, edge i.val j.val=true ↔ FlatVega.graph i j :=
  by decide +kernel

private theorem flat_independent (m : Nat) : independent m=true ↔
    ∀ i j : Fin 13, bit m i.val=true → bit m j.val=true → ¬FlatVega.graph i j := by
  constructor
  · intro h i j bi bj adj
    have a := (every_iff 13 _).mp h i.val i.isLt
    have b := (guard_iff _ _).mp a bi
    have d := (every_iff 13 _).mp b j.val j.isLt
    exact (forbid_iff _ _).mp d bj ((original_edge i j).mpr adj)
  · intro h
    apply (every_iff 13 _).mpr
    intro i hi
    apply (guard_iff _ _).mpr
    intro bi
    apply (every_iff 13 _).mpr
    intro j hj
    apply (forbid_iff _ _).mpr
    intro bj adj
    exact h ⟨i,hi⟩ ⟨j,hj⟩ bi bj ((original_edge _ _).mp adj)

theorem independent_support (m : Nat) : independent m=true ↔
    ∀ v∈support m, ∀ w∈support m, ¬Adj v w := by
  rw [flat_independent]
  constructor
  · intro h v hv w hw e
    exact h (FlatVega.flatten v) (FlatVega.flatten w) ((mem_support m v).mp hv)
      ((mem_support m w).mp hw) ((FlatVega.graph_agrees v w).mp e)
  · intro h i j hi hj e
    let v := FlatVega.flatten.symm i
    let w := FlatVega.flatten.symm j
    have hv : v∈support m := (mem_support m v).mpr (by simpa [v] using hi)
    have hw : w∈support m := (mem_support m w).mpr (by simpa [w] using hj)
    exact h v hv w hw ((FlatVega.graph_agrees v w).mpr (by simpa [v,w] using e))

private theorem sum_fin (n : Nat) (f : Nat → Nat) :
    (∑ i : Fin n,f i.val) = tabulateSum n f := by
  induction n with
  | zero => simp [tabulateSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n,f i.val) + f n = tabulateSum n f + f n
    rw [ih]

def weighting (c d : Nat) (x y z : ℝ) (v : Vertex) : ℝ :=
  x + (VegaCycleCensus.indicator c (FlatVega.flatten v).val : ℝ)*y +
    (VegaCycleCensus.indicator d (FlatVega.flatten v).val : ℝ)*z

theorem mass_support (m c d : Nat) (x y z : ℝ) :
    (∑ v∈support m,weighting c d x y z v) =
    VegaFaceMass.value x y z (profile c d m) := by
  let term (i : Fin 13) : ℝ := if bit m i.val then
    x + (VegaCycleCensus.indicator c i.val : ℝ)*y + (VegaCycleCensus.indicator d i.val : ℝ)*z else 0
  let pick (e : Nat) (i : Nat) := choose (bit m i) (VegaCycleCensus.indicator e i)
  have form (i : Fin 13) : term i = (VegaCycleCensus.indicator m i.val : ℝ)*x +
      (pick c i.val : ℝ)*y + (pick d i.val : ℝ)*z := by
    cases h : bit m i.val <;> simp [term,pick,VegaCycleCensus.indicator,choose,h]
  have count : (∑ i : Fin 13,(VegaCycleCensus.indicator m i.val : ℝ)) = (size m : ℝ) := by
    exact_mod_cast sum_fin 13 (VegaCycleCensus.indicator m)
  have countC (e : Nat) : (∑ i : Fin 13,(pick e i.val : ℝ)) = (overlap m e : ℝ) := by
    exact_mod_cast sum_fin 13 (pick e)
  calc
    _ = ∑ v,term (FlatVega.flatten v) := by simp only [support,Finset.sum_filter,term,weighting]
    _ = ∑ i,term i := FlatVega.flatten.sum_comp _
    _ = _ := by
      simp only [form,Finset.sum_add_distrib,← Finset.sum_mul,count,countC,VegaFaceMass.value,profile]

def independentMasses (c d : Nat) (x y z : ℝ) : Set ℝ :=
  {h | ∃ I : Finset Vertex, (∀ v∈I,∀ w∈I,¬Adj v w) ∧ (∑ v∈I,weighting c d x y z v)=h}

theorem scores_are_physical (c d : Nat) (x y z : ℝ) :
    independentMasses c d x y z = originalScores c d x y z := by
  ext h
  constructor
  · rintro ⟨I,ind,mass⟩
    obtain ⟨m,hm⟩ := all_supports I
    subst I
    exact ⟨m.val,m.isLt,(independent_support _).mpr ind,(mass_support _ _ _ _ _ _).symm.trans mass⟩
  · rintro ⟨m,_,ind,mass⟩
    exact ⟨support m,(independent_support _).mp ind,(mass_support _ _ _ _ _ _).trans mass⟩

theorem greatest_original_independent_mass (c d : Nat) (cs : c<8192) (ds : d<8192)
    (cp : pentagon c=true) (dp : pentagon d=true) (u a b : ℝ)
    (hu : 0≤u) (ha : 0≤a) (hb : 0≤b) :
    IsGreatest (independentMasses c d (u/13) (a/5) (b/5))
      (if exceptionalPair c d then
        VegaFaceMass.ceiling (u/13) (a/5) (b/5) - min (u/13) (min (a/5) (b/5))
      else VegaFaceMass.ceiling (u/13) (a/5) (b/5)) := by
  rw [scores_are_physical]
  exact every_original_face c d cs ds cp dp u a b hu ha hb

end
end VegaFaceMasks.Physical
#print axioms VegaFaceMasks.Physical.independent_support
#print axioms VegaFaceMasks.Physical.mass_support
#print axioms VegaFaceMasks.Physical.scores_are_physical
#print axioms VegaFaceMasks.Physical.greatest_original_independent_mass
