prelude
import Support26407FirstBatched
import Support26407FirstMass
import Support26407BranchCap
import Support26407SieveFloor
import Support26407ZeroFree

namespace Support26407BranchValues
open Force8191Euler Support26407DirectMasks Support26407PackingMass Support26407PackingCosts
open Support26407ChainGeometry Support26407PackingLedger Support26407PackingDP
open Support26407FirstCheck Support26407FirstBatched Support26407FirstValues Support26407ZeroSorted
open Support26407ForestAnchors Support26407FactorSupport Repeated41TailRows Support26407SieveBox

/-- All numerical checks for a fixed augmented core and list of excluded roots. -/
structure Checked (K ban : List Nat) (r : Row) (pure : Bool) : Prop where
  edges : Support26407BranchCap.edges (eulerNum K) K.prod (minPrime K) ban r pure = true
  rays : (List.range (2^(fastAnchors K).length)).all (tile (minPrime K) (fastAnchors K) ban r) = true
  exceptions : special (fastAnchors K) r = true
  large : (!pure || (fastAnchors K).all (fun q => decide (128≤q))) = true
  floor : 18128≤Support26407SieveFloor.eulerFloor K
  shortfall : eulerNum K*((exceptionalFloor+1)*(exceptionalFloor+1))*L <
    (2*K.prod*(exceptionalFloor*exceptionalFloor))*
      (L-Support26407FirstBatched.cost (minPrime K) (fastAnchors K) ban r)

theorem tagged {K ban : List Nat} {r : Row} {pure : Bool} (ok : Checked K ban r pure)
    (s : Nat) (nz : s≠0) (inc : s &&& (2^(unusedAnchors K).length-1)=s)
    (q a b : Nat) (label : s=mask (unusedAnchors K) q)
    (ha : 0<a) (shape : q+1=2^a*41^b*(choose s (unusedAnchors K)).prod)
    (above : minPrime K<q) (allow : q∉ban) (prime : PrimeDivisors q) :
    rate r q ≤ charges r.prices s := by
  rw [agree] at inc label shape
  by_cases member : q∈keys r
  · have price := List.all_eq_true.mp ok.exceptions q member
    change (mask (fastAnchors K) q == 0 || decide (rate r q ≤ charges r.prices (mask (fastAnchors K) q))) = true at price
    rw [←label] at price
    rcases Bool.or_eq_true_iff.mp price with zero|paid
    · exact False.elim (nz (beq_iff_eq.mp zero))
    · exact of_decide_eq_true paid
  · have outside : q∉ban ++ keys r := fun hq => (List.mem_append.mp hq).elim allow member
    have size := Nat.pow_pos (n:=(fastAnchors K).length) (by decide : 0<2)
    have le := inc ▸ (Nat.and_le_right (n:=s) (m:=2^(fastAnchors K).length-1))
    have row := List.all_eq_true.mp ok.rays s (List.mem_range.mpr (by omega))
    rcases Bool.or_eq_true_iff.mp row with zero|plane
    · exact False.elim (nz (beq_iff_eq.mp zero))
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
      apply Nat.le_trans (Nat.min_le_left ..)
      apply Support26407ChainRectangle.ceil_le_of_cover (by have := prime.1; omega)
      apply Support26407ZeroCheck.plane_bound above outside prime _ (i:=i) (b:=b) _ plane
      rw [shape,Nat.pow_succ]
      ac_rfl

theorem exclude {V K out ban : List Nat} {r : Row} {pure : Bool} (ok : Checked K ban r pure)
    (laws : Laws V K out) (ordinary : ∀t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (simple : ∀ p∈V, ∀ t∈V, ¬t*t∣p+1)
    (outside : ∀ q∈out,minPrime K<q ∧ q∉ban) {u v : Nat}
    (hu : exceptionalFloor≤u) (hv : exceptionalFloor≤v)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod) : False := by
  have hF : 0<exceptionalFloor := by decide +kernel
  have anchors (hp : pure=true) (t : Nat) (ht : t∈unusedAnchors K) : 128≤t := by
    have h := ok.large
    rw [hp] at h
    rw [agree] at ht
    exact of_decide_eq_true (List.all_eq_true.mp h t ht)
  have path := Support26407BranchCap.cap r pure ok.edges laws ordinary outside anchors
    (Nat.lt_of_lt_of_le hF hu) (Nat.lt_of_lt_of_le hF hv) balance
  have total := Support26407FirstMass.total laws ordinary simple (rate r) path r.prices
    Support26407ZeroFree.freeRoots (minPrime K) ban outside (fun q a b ha hA hB form above prime =>
      Support26407ZeroFree.freeRoots_complete q a b ha hA hB form
        (Nat.lt_of_le_of_lt (Nat.le_max_left ..) above) prime) (tagged ok)
  rw [agree] at total
  exact Support26407PackingMass.exclude hu hv V K out
    (fun p hp => Nat.lt_trans Nat.zero_lt_one (ordinary p hp).1.1) laws.parts
    (denominator_pos out (fun p hp => (ordinary p (outside_mem laws hp)).1.1))
    (Support26407PackingCosts.cost out) (fun _ hp => cover out hp) total ok.shortfall balance

#print axioms tagged
#print axioms exclude
end Support26407BranchValues
