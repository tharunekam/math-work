module
prelude
public import FrontierCachedSearch
public import FrontierNormalization
public import FrontierIndex
public import SortedTripleMask

@[expose] public section
namespace Erdos41.GlobalCubicCertificate

/-- Exact data recorded by an explicit row, using one-based ranks and a
zero-based witness index. -/
def Attains (r : List Nat) (n p q atIndex : Nat) : Prop :=
  r.length=n ∧ r.Pairwise (· < ·) ∧ PrefixTransplant.B3 (fun x => x∈r) ∧
  ((List.range n).all fun i => decide (q*(r[i]?.getD 0)≤p*(i+1)^3))=true ∧
  atIndex<n ∧ q*(r[atIndex]?.getD 0)=p*(atIndex+1)^3

/-- A zero-rooted strict deadline refutation proves a lower bound for every
increasing B₃ row of the displayed length, regardless of its first entry. -/
theorem lower (p q k ceiling : Nat) (hq : 0<q)
    (cert : FrontierCachedSearch.run ceiling (fun i => (p*i^3-1)/q) k 1 [0]=true)
    (f : Fin (k+1) → Nat) (strict : ∀i j, i<j → f i<f j)
    (hB : PrefixTransplant.B3 (fun x => ∃i, f i=x)) :
    ∃i, p*(i.val+1)^3≤q*f i := by
  classical
  let d := fun i => (p*i^3-1)/q
  have pass : FrontierCandidates.empty d k 1 [0]=true := by
    simpa only [FrontierCachedSearch.run_eq ceiling d k 1 [0] (by simp)] using
      (show FrontierCachedSearch.run ceiling d k 1 [0]=true from cert)
  have no := (FrontierIndex.empty_iff d (k+1)).mp ((FrontierNormalization.empty_iff_zero_seed d k).mpr pass)
  apply Classical.byContradiction
  intro none
  have bound (i : Fin (k+1)) : f i≤d (i.val+1) := by
    have lt := Nat.lt_of_not_ge (fun h => none ⟨i,h⟩)
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [Nat.mul_comm]
    omega
  let g : (i : Fin (k+1)) → Fin (d (i.val+1)+1) := fun i => ⟨f i,Nat.lt_succ_of_le (bound i)⟩
  exact no ⟨g,strict,hB⟩

end Erdos41.GlobalCubicCertificate
#print axioms Erdos41.GlobalCubicCertificate.lower
