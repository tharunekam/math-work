module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedMixedShellCharge
public import ForwardAnchorBands
public import CnfWordPacking
public import CnfPolynomialDecay
public import CofinalZeroRatio

@[expose] public section
namespace Erdos41.OriginalCnfDigitLimit
open CnfInterchange CanonicalDigitContexts Set Filter
open scoped Topology

/-- The grammar produces canonical digits of ordinary sites and generates
a numeral for every positive site. Zero is irrelevant to the counting interval. -/
structure Presents {ν : Type} (G : Grammar ν) (root : ν) (base : Nat) (A : Set Nat) : Prop where
  sound : ∀ w,Derives G root w → CanonicalPrefix w ∧ Digits base w ∧ value base w∈A
  covers : ∀ n∈A,0<n → ∃ w,Derives G root w ∧ value base w=n

theorem finite {ν : Type} (G : Grammar ν) (root : ν) (A : Set Nat) (B : NtupleCondition A 3)
    (base H J : Nat) (hb : 0<base) (below : H<base^J) (model : Presents G root base A) :
    (A∩Icc 1 H).ncard≤(J+1)+G.terminal.length*(J+1)+G.binary.length*((J+1)*((J+1)*(J+1))) := by
  classical
  let data := (ForwardAnchorBands.sites A H).toList
  let pick (n : Nat) := if h : ∃ w,Derives G root w ∧ value base w=n then h.choose else []
  have member {n : Nat} (hn : n∈data) : n∈A ∧ 1≤n ∧ n≤H :=
    (ForwardAnchorBands.member A H n).mp (Finset.mem_toList.mp hn)
  have chosen (n : Nat) (hn : n∈data) : Derives G root (pick n) ∧ value base (pick n)=n := by
    have h := model.covers n (member hn).1 (member hn).2.1
    simpa only [pick,dif_pos h] using h.choose_spec
  have clean : (data.map pick).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (Finset.nodup_toList (ForwardAnchorBands.sites A H))
    intro i j hi hj ne equal
    exact ne ((chosen i hi).2.symm.trans ((congrArg (value base) equal).trans (chosen j hj).2))
  have counted := CnfWordPacking.word_count (G:=G) (root:=root) (P:=fun n => n∈A)
    (UnfoldedMixedShellCharge.unique A B) (base:=base) (J:=J) hb
    (fun w dw _ => model.sound w dw) (data.map pick) clean (by
      intro w hw
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hw
      obtain ⟨dw,num⟩ := chosen n hn
      have small : value base (pick n)<base^J := by
        rw [num]
        exact (member hn).2.2.trans_lt below
      exact ⟨dw,length_of_lt_power base J hb (pick n) (model.sound _ dw).1 small⟩)
  simpa only [data,List.length_map,Finset.length_toList,ForwardAnchorBands.card] using counted

theorem eventually_below {ν : Type} (G : Grammar ν) (root : ν) (A : Set Nat)
    (B : NtupleCondition A 3) (base : Nat) (hb : 1<base) (model : Presents G root base A)
    (p : Nat) : ∃ start : Nat,∀ N,start≤N → p*(A∩Icc 1 N).ncard^3<N := by
  let C := 1+G.terminal.length+G.binary.length
  apply CnfPolynomialDecay.eventually_below (fun N => (A∩Icc 1 N).ncard) base C hb _ p
  intro N J below
  have small : J+1≤(J+1)^3 := by
    have cmp := Nat.pow_le_pow_right (Nat.zero_lt_succ J) (show 1≤3 by decide)
    simpa only [Nat.pow_one] using cmp
  calc
    _ ≤ (J+1)+G.terminal.length*(J+1)+G.binary.length*((J+1)*((J+1)*(J+1))) :=
      finite G root A B base N J (by omega) below model
    _ ≤ (J+1)^3+G.terminal.length*(J+1)^3+G.binary.length*((J+1)*((J+1)*(J+1))) :=
      Nat.add_le_add_right (Nat.add_le_add small (Nat.mul_le_mul_left _ small)) _
    _ = C*(J+1)^3 := by dsimp [C]; ring

theorem tendsto {ν : Type} (G : Grammar ν) (root : ν) (A : Set Nat)
    (B : NtupleCondition A 3) (base : Nat) (hb : 1<base) (model : Presents G root base A) :
    Tendsto (fun N : Nat => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
  CountCubicTendsto.zero _ (eventually_below G root A B base hb model)

/-- The Erdős 41 conclusion for an ordinary B₃ set presented by any finite CNF grammar. -/
theorem zero {ν : Type} (G : Grammar ν) (root : ν) (A : Set Nat)
    (B : NtupleCondition A 3) (base : Nat) (hb : 1<base) (model : Presents G root base A) :
    atTop.liminf (fun N : Nat => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  apply CofinalZeroRatio.zero
  intro p _ n
  obtain ⟨s,late⟩ := eventually_below G root A B base hb model p
  exact ⟨max n s,Nat.le_max_left _ _,late _ (Nat.le_max_right _ _)⟩

end Erdos41.OriginalCnfDigitLimit
#print axioms Erdos41.OriginalCnfDigitLimit.finite
#print axioms Erdos41.OriginalCnfDigitLimit.eventually_below
#print axioms Erdos41.OriginalCnfDigitLimit.tendsto
#print axioms Erdos41.OriginalCnfDigitLimit.zero
