import FleetHelpers.ApexTransversal

namespace FleetHelpers.LinkRestriction
open Finset FleetHelpers.ApexTransversal
variable {V : Type*} [DecidableEq V]

def kept (L : Finset (Finset V)) (Y : Finset V) (r : Nat) :=
  L \ Y.powersetCard r

def lost (L : Finset (Finset V)) (Y : Finset V) (r : Nat) :=
  (L ∩ Y.powersetCard r).card

theorem exactLoss (L : Finset (Finset V)) (Y : Finset V) (r : Nat) :
    (kept L Y r).card + lost L Y r = L.card := by
  exact card_sdiff_add_card_inter _ _

theorem independent (L : Finset (Finset V)) (Y : Finset V) (r : Nat)
    (unif : L.IsUniform r) : (kept L Y r).IsHypergraphIndependent Y := by
  intro Q h sub
  obtain ⟨mem,missing⟩ := mem_sdiff.mp h
  exact missing (mem_powersetCard.mpr ⟨sub,unif Q mem⟩)

theorem keptUniform (L : Finset (Finset V)) (Y : Finset V) (r : Nat) (u : L.IsUniform r) :
    (kept L Y r).IsUniform r :=
  fun Q h => u Q (mem_sdiff.mp h).1

theorem rebuildLoss (F L : Finset (Finset V)) (Y : Finset V) (r : Nat) :
    (attachLink F (kept L Y r)).card + lost L Y r = (attachLink F L).card := by
  rw [cardAttach,cardAttach,Nat.add_assoc,exactLoss]

theorem preservesSafety (F L : Finset (Finset V)) (Y : Finset V) (r k : Nat)
    (safe : ¬(attachLink F L).ContainsCompleteHypergraph (r+1) (k+1)) :
    ¬(attachLink F (kept L Y r)).ContainsCompleteHypergraph (r+1) (k+1) := by
  obtain ⟨oldSafe,newSafe⟩ := (safeIff F L r k).mp safe
  apply (safeIff F _ r k).mpr
  refine ⟨oldSafe,?_⟩
  intro Q hk hF inc
  exact newSafe Q hk hF (fun E hE => (mem_sdiff.mp (inc hE)).1)

theorem transfer (F L : Finset (Finset V)) (Y : Finset V) (r k h M : Nat)
    (u : L.IsUniform r) (s : ¬(attachLink F L).ContainsCompleteHypergraph (r+1) (k+1))
    (budget : lost L Y r ≤ h)
    (cap : ∀ J : Finset (Finset V), J.IsUniform r → J.IsHypergraphIndependent Y →
      ¬(attachLink F J).ContainsCompleteHypergraph (r+1) (k+1) →
      (attachLink F J).card ≤ M) :
    (attachLink F L).card ≤ M+h := by
  have q := cap (kept L Y r) (keptUniform L Y r u) (independent L Y r u) (preservesSafety F L Y r k s)
  have z := rebuildLoss F L Y r
  omega

theorem equalityDegree (F L : Finset (Finset V)) (Y : Finset V) (r h M D : Nat)
    (budget : lost L Y r ≤ h) (cap : (attachLink F (kept L Y r)).card ≤ M)
    (eqn : (attachLink F L).card = M+h)
    (extremalDegree : (attachLink F (kept L Y r)).card=M → (kept L Y r).card≤D) :
    lost L Y r=h ∧ (attachLink F (kept L Y r)).card=M ∧ L.card≤D+h := by
  have count := rebuildLoss F L Y r
  have rank := exactLoss L Y r
  have extremal : (attachLink F (kept L Y r)).card=M := by omega
  have bound := extremalDegree extremal
  exact ⟨by omega,extremal,by omega⟩

end FleetHelpers.LinkRestriction
