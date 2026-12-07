import W51SponsorBlackSiteSearch
import W51SponsorTwoSidedPacked

/-! A kernel-checkable upper-bound certificate for the sparse black-site search.
Every row has one supplied time of physical disagreement, which need not be
its first. Children are all the possible next black sites before that time. -/
namespace W51.SponsorBlackSiteCertificate

open Ruliology.CellularAutomata
open Rule30PeriodTwoWidth13 (wtH enc)
open W51.SponsorTwoSidedPopulation (Pass)
open W51.SponsorTwoSidedPacked (atCenter atCenter_eq)
open W51.SponsorTwoSidedSearch (frontier frontier_spec)
open W51.SponsorBlackSiteSearch (Reached initialPrefix)

def correct (b : Nat → Bool) (H : Nat) (death : Nat → Nat) (z : Nat) : Bool :=
  decide (death z≤H) && (atCenter (b 0) z (death z) != b (death z))

def check (b : Nat → Bool) (H : Nat) (death : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, z => correct b H death z
  | r+1, start, z => correct b H death z && (List.range (2*death z-start)).all fun k =>
      let j := start+k
      check b H death r (j+1) (z+2^j)

theorem reached_checked (b : Nat → Bool) (H M : Nat) (death : Nat → Nat)
    (root : check b H death M 0 0=true) {m start z : Nat} (member : Reached death m start z) :
    m≤M → check b H death (M-m) start z=true := by
  induction member with
  | empty => exact fun _ => by simpa using root
  | @add m start prior y j parent le eq black bound ih =>
    intro enough
    have earlier := ih (by omega)
    rw [show M-m=(M-(m+1))+1 by omega,check] at earlier
    have all := (Bool.and_eq_true_iff.mp earlier).2
    have entry := List.all_eq_true.mp all (j-start) (List.mem_range.mpr (by omega))
    have index : start+(j-start)=j := by omega
    have child : initialPrefix y (j+1)=prior+2^j := by
      rw [eq]
      simp [initialPrefix,enc,black,Nat.add_comm]
    rw [child]
    simpa only [index] using entry

private theorem checked_root {b H death r start z} (ok : check b H death r start z=true) :
    correct b H death z=true := by
  cases r with
  | zero => exact ok
  | succ r => exact (Bool.and_eq_true_iff.mp ok).1

theorem sound (b : Nat → Bool) (H M : Nat) (death : Nat → Nat) (root : check b H death M 0 0=true) :
    ∀ y, wtH y y≤M → ¬Pass b y H := by
  have witness {m start z : Nat} (member : Reached death m start z) (le : m≤M) :
      death z≤H ∧ atCenter (b 0) z (death z)≠b (death z) := by
    have bit := checked_root (reached_checked b H M death root member le)
    simpa [correct] using bit
  apply W51.SponsorBlackSiteSearch.exhaustive b death M H
  · intro m start prior member small pass
    have bad := (witness member (by omega)).2
    exact bad ((atCenter_eq _ _ _).trans (pass _ (Nat.le_refl _)))
  · intro m start z member small pass
    have bad := witness member small
    exact bad.2 ((atCenter_eq _ _ _).trans (pass _ bad.1))

theorem empty (b : Nat → Bool) (H M : Nat) (death : Nat → Nat) (root : check b H death M 0 0=true) :
    frontier b M H=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z member
  obtain ⟨size,valid,pop⟩ := (frontier_spec b M H z).mp member
  exact sound b H M death root z (Nat.le_trans (W51.SponsorPopulationDeadline.total_count (2*H) z size) pop) valid

/-- A computable witness source. The certificate independently checks the claimed mismatch. -/
def findMismatch (b : Nat → Bool) (z : Nat) (H : Nat) : Nat :=
  ((List.range (H+1)).find? fun t => atCenter (b 0) z t != b t).getD (H+1)

theorem calibration : frontier Rule30PeriodTwoCoupled.altCol 3 7=[] :=
  empty _ 7 3 (fun z => findMismatch Rule30PeriodTwoCoupled.altCol z 7) (by decide +kernel)

#print axioms reached_checked
#print axioms sound
#print axioms empty
#print axioms calibration
end W51.SponsorBlackSiteCertificate
