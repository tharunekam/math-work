import W51BinaryTraceCompactness
import Ruliology.CellularAutomata.Rule30PeriodTwoExclusions

/-! Exact finite tests for the entire one-sided warm right-wall language.
Source rows and start times may vary between successful finite tests. -/
namespace W51.SponsorWarmLanguage

open Ruliology.CellularAutomata
open Rule30Jen (rule)
open Rule30Ether (drv drv_init drv_col0)
open Rule30PeriodTwoSideways (u R2n u_R2n_and_not_finSupp_Psi_of_R2n)
open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open Rule30PeriodTwoWidth13 (enc enc_lt testBit_enc)
open W51.BinaryTraceCompactness (Row Agree)

theorem causal (c a b : Row) (t p : Nat)
    (same : ∀ j, 1≤j → j≤p+t → a j=b j) : drv c a t p=drv c b t p := by
  induction t generalizing p with
  | zero =>
    cases p with
    | zero => rw [drv_col0,drv_col0]
    | succ p => rw [drv_init _ _ _ (by omega),drv_init _ _ _ (by omega)]; exact same _ (by omega) (by omega)
  | succ t ih =>
    cases p with
    | zero => rw [drv_col0,drv_col0]
    | succ p =>
      change rule (drv c a t p) (drv c a t (p+1)) (drv c a t (p+2))=_
      rw [ih p (fun j hj room => same j hj (by omega)),
        ih (p+1) (fun j hj room => same j hj (by omega)),
        ih (p+2) (fun j hj room => same j hj (by omega))]
      rfl

def warm (r : Row) (j : Nat) := u r (1+j)
def cover (b : Row) (n : Nat) :=
  (List.range (2^(2*n+2))).any fun y => (List.range n).all fun j => warm (rowOfNat y) j == b j

theorem prefix_iff (b : Row) (n : Nat) :
    cover b n=true ↔ ∃ r, Agree n (warm r) b := by
  simp only [cover,List.any_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨y,_,ok⟩
    exact ⟨rowOfNat y,ok⟩
  · rintro ⟨r,ok⟩
    let y := enc (fun j => r (j+1)) (2*n+2)
    refine ⟨y,enc_lt _ _,fun j small => ?_⟩
    apply Eq.trans _ (ok j small)
    apply causal
    intro p positive inside
    obtain ⟨i,rfl⟩ : ∃ i, p=i+1 := ⟨p-1,by omega⟩
    change y.testBit i=r (i+1)
    dsimp only [y]
    rw [testBit_enc,decide_eq_true (show i<2*n+2 by omega),Bool.true_and]

theorem all_prefixes (b : Row) :
    (∃ r, warm r=b) ↔ ∀ n, cover b n=true := by
  have continuous : W51.BinaryTraceCompactness.FiniteUse warm := by
    intro j
    refine ⟨2*j+5,fun a b same => ?_⟩
    apply causal
    exact fun p _ small => same p (by omega)
  rw [W51.BinaryTraceCompactness.closed_image warm continuous]
  exact ⟨fun h n => (prefix_iff b n).mpr (h n),fun h n => (prefix_iff b n).mp (h n)⟩

theorem finite_obstruction (b : Row) :
    (¬∃ r, warm r=b) ↔ ∃ n, cover b n=false := by
  rw [all_prefixes]
  constructor
  · intro absence
    apply Classical.byContradiction
    intro none
    apply absence
    intro n
    cases e : cover b n with
    | true => rfl
    | false => exact (none ⟨n,e⟩).elim
  · rintro ⟨n,miss⟩ all
    have ok := all n
    simp [miss] at ok

/-- Successful prefixes may be read at arbitrarily different positive start epochs. -/
theorem variable_starts (b : Row) :
    (∃ r, warm r=b) ↔ ∀ n, ∃ r s, 1≤s ∧ Agree n (fun j => u r (s+j)) b := by
  constructor
  · rintro ⟨r,eq⟩ n
    exact ⟨r,1,Nat.le_refl _,fun j _ => congrFun eq j⟩
  · intro all
    apply (all_prefixes b).mpr
    intro n
    obtain ⟨r,s,positive,agree⟩ := all n
    apply (prefix_iff b n).mpr
    refine ⟨R2n (s-1) r,fun j small => ?_⟩
    rw [warm,(u_R2n_and_not_finSupp_Psi_of_R2n (s-1) r).1,show 1+j+(s-1)=s+j by omega]
    exact agree j small

#print axioms causal
#print axioms prefix_iff
#print axioms all_prefixes
#print axioms finite_obstruction
#print axioms variable_starts
end W51.SponsorWarmLanguage
